//! The symbolic primitives and the trace in Rust. This is the instance that
//! Lean proves `client_authentication` for, and the one that `check` runs.
//! Each term, entry and encoding matches dylean's term for term, so Lean maps
//! a native trace onto a dylean trace position by position.

// Explicit matches, index loops and pushes translate directly to the Aeneas
// models. `vec![..]` would need `MaybeUninit`, which Aeneas does not model.
#![allow(clippy::question_mark, clippy::manual_map, clippy::vec_init_then_push)]

use super::roles::{Codec, Crypto, Deductions, Env, Node, Opening, Recipe, SignedRoot, derive};
use super::{Event, History};

/// A byte string in the symbolic protocol. Concatenation preserves its boundary.
#[derive(Clone)]
#[cfg_attr(not(hax), derive(Debug))]
pub enum Bytes {
    Literal(Vec<u8>),
    Concat(Box<Bytes>, Box<Bytes>),
    Random {
        time: usize,
        len: usize,
    },
    Hash(Box<Bytes>),
    VerificationKey(Box<Bytes>),
    Signature {
        key: Box<Bytes>,
        nonce: Box<Bytes>,
        message: Box<Bytes>,
    },
}

/// Equal constructors with equal contents.
impl PartialEq for Bytes {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Literal(a), Self::Literal(b)) => *a == *b,
            (Self::Concat(a, b), Self::Concat(c, d)) => **a == **c && **b == **d,
            (Self::Random { time: t, len: l }, Self::Random { time: u, len: m }) => {
                *t == *u && *l == *m
            }
            (Self::Hash(a), Self::Hash(b)) => **a == **b,
            (Self::VerificationKey(a), Self::VerificationKey(b)) => **a == **b,
            (
                Self::Signature {
                    key: k,
                    nonce: n,
                    message: m,
                },
                Self::Signature {
                    key: k2,
                    nonce: n2,
                    message: m2,
                },
            ) => **k == **k2 && **n == **n2 && **m == **m2,
            _ => false,
        }
    }
}

impl Eq for Bytes {}

impl Bytes {
    fn pair(left: Self, right: Self) -> Self {
        Self::Concat(Box::new(left), Box::new(right))
    }

    fn parts(&self) -> Option<(&Self, &Self)> {
        match self {
            Self::Concat(left, right) => Some((left, right)),
            _ => None,
        }
    }

    /// The length that dylean assigns: hashes and verification keys have 32
    /// bytes and signatures 64.
    fn length(&self) -> Count {
        match self {
            Self::Literal(b) => Count::from_usize(b.len()),
            Self::Random { len, .. } => Count::from_usize(*len),
            Self::Hash(_) | Self::VerificationKey(_) => Count::from_usize(32),
            Self::Signature { .. } => Count::from_usize(64),
            Self::Concat(l, r) => Count::add(&l.length(), &r.length(), 0),
        }
    }
}

/// A natural number of any size, so that lengths never overflow. `More(low,
/// high)` is `low + 2^31 * high` with `low < 2^31`. The highest group is not
/// zero, so each number has exactly one form.
#[cfg_attr(not(hax), derive(Clone, Debug))]
pub enum Count {
    Zero,
    More(u32, Box<Count>),
}

impl PartialEq for Count {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Zero, Self::Zero) => true,
            (Self::More(a, b), Self::More(c, d)) => *a == *c && **b == **d,
            _ => false,
        }
    }
}

impl Count {
    /// `low + 2^31 * high`, in the one form.
    fn group(low: u32, high: Count) -> Count {
        if low == 0 && matches!(high, Count::Zero) {
            Count::Zero
        } else {
            Count::More(low, Box::new(high))
        }
    }

    fn low(&self) -> u32 {
        match self {
            Count::Zero => 0,
            Count::More(low, _) => *low,
        }
    }

    fn high(&self) -> &Count {
        match self {
            Count::Zero => self,
            Count::More(_, high) => high,
        }
    }

    fn from_usize(n: usize) -> Count {
        if n == 0 {
            Count::Zero
        } else {
            Count::group((n & 0x7fff_ffff) as u32, Count::from_usize(n >> 31))
        }
    }

    /// `a + b + carry` for a carry of 0 or 1.
    fn add(a: &Count, b: &Count, carry: u32) -> Count {
        if matches!(a, Count::Zero) && matches!(b, Count::Zero) && carry == 0 {
            return Count::Zero;
        }
        let sum = a.low() + b.low() + carry;
        Count::group(sum & 0x7fff_ffff, Count::add(a.high(), b.high(), sum >> 31))
    }

    /// `None` if the number does not fit in `usize`.
    fn to_usize(&self) -> Option<usize> {
        match self {
            Count::Zero => Some(0),
            Count::More(low, high) => {
                let Some(high) = high.to_usize() else {
                    return None;
                };
                if high > usize::MAX >> 31 {
                    return None;
                }
                Some((high << 31) | *low as usize)
            }
        }
    }
}

fn word(group: u32) -> Bytes {
    Bytes::Literal(group.to_le_bytes().to_vec())
}

// Comparse encodes a natural number as big-endian groups of 31 bits.
// Each group is a little-endian four-byte literal, followed by the suffix.
// Every group except the last has its top bit set.
fn nat(n: &Count, suffix: Bytes) -> Bytes {
    let mut result = Bytes::pair(word(n.low()), suffix);
    let mut rest = n.high();
    loop {
        let Count::More(low, high) = rest else {
            return result;
        };
        result = Bytes::pair(word(*low | 0x8000_0000), result);
        rest = high;
    }
}

fn read_nat(mut input: &Bytes) -> Option<(Count, &Bytes)> {
    let mut value = Count::Zero;
    loop {
        let Some((first, rest)) = input.parts() else {
            return None;
        };
        let Bytes::Literal(word) = first else {
            return None;
        };
        if word.len() != 4 {
            return None;
        }
        let group = u32::from_le_bytes([word[0], word[1], word[2], word[3]]);
        if matches!(value, Count::Zero) && group == 0x8000_0000 {
            return None;
        }
        value = Count::group(group & 0x7fff_ffff, value);
        if group < 0x8000_0000 {
            return Some((value, rest));
        }
        input = rest;
    }
}

/// A natural number that must fit in `usize`.
fn read_usize(input: &Bytes) -> Option<(usize, &Bytes)> {
    let Some((n, rest)) = read_nat(input) else {
        return None;
    };
    let Some(n) = n.to_usize() else {
        return None;
    };
    Some((n, rest))
}

fn empty() -> Bytes {
    Bytes::Literal(Vec::new())
}

fn field(b: Bytes, suffix: Bytes) -> Bytes {
    let len = b.length();
    nat(&len, Bytes::pair(b, suffix))
}

fn read_field(b: &Bytes) -> Option<(&Bytes, &Bytes)> {
    let Some((len, rest)) = read_nat(b) else {
        return None;
    };
    let Some((value, suffix)) = rest.parts() else {
        return None;
    };
    if value.length() == len {
        Some((value, suffix))
    } else {
        None
    }
}

fn fields(elements: &[Bytes]) -> Bytes {
    let mut result = empty();
    let mut i = elements.len();
    while i > 0 {
        i -= 1;
        result = field(elements[i].clone(), result);
    }
    result
}

/// `None` also if there are more than `usize::MAX` fields.
fn read_fields(mut input: &Bytes) -> Option<Vec<Bytes>> {
    let mut result = Vec::new();
    while !(*input == empty()) {
        let Some((value, rest)) = read_field(input) else {
            return None;
        };
        if result.len() == usize::MAX {
            return None;
        }
        result.push(value.clone());
        input = rest;
    }
    Some(result)
}

fn hash_node(tag: u8, content: Bytes) -> Bytes {
    let mut tag_byte = Vec::new();
    tag_byte.push(tag);
    Bytes::Hash(Box::new(Bytes::pair(Bytes::Literal(tag_byte), content)))
}

/// A participant name. `bytes` is its UTF-8 encoding, as in a compromise leak.
pub trait Name: Clone + PartialEq {
    fn bytes(&self) -> Vec<u8>;
}

#[cfg(not(hax))]
impl Name for String {
    fn bytes(&self) -> Vec<u8> {
        self.as_bytes().to_vec()
    }
}

/// One trace position. Each variant carries the data of the dylean entry.
#[cfg_attr(not(hax), derive(Clone, Debug))]
pub enum Entry<P> {
    Network(Bytes),
    /// A fresh value of this length.
    Random(usize),
    PublicKey(P, Bytes),
    SecretKey(P, Bytes),
    State(P, Vec<Bytes>),
    ServerAuthenticated(P, Bytes),
    ClientAccept(P, Bytes),
    /// The owner and the secret key that leaked.
    KeyCompromised(P, Bytes),
    /// The owner and the elements that leaked.
    StateCompromised(P, Vec<Bytes>),
}

/// The trace of the native execution, one entry per position.
pub struct Trace<P> {
    pub entries: Vec<Entry<P>>,
}

fn receive<P>(trace: &Trace<P>, handle: usize) -> Option<&Bytes> {
    match trace.entries.get(handle) {
        Some(Entry::Network(msg)) => Some(msg),
        _ => None,
    }
}

impl<P> Deductions for Trace<P> {
    type Bytes = Bytes;
    fn receive(&self, h: usize) -> Option<Bytes> {
        match receive(self, h) {
            Some(b) => Some(b.clone()),
            None => None,
        }
    }
    fn literal(&self, b: &[u8]) -> Bytes {
        Bytes::Literal(b.to_vec())
    }
    fn concat(&self, l: Bytes, r: Bytes) -> Bytes {
        Bytes::pair(l, r)
    }
    fn split(&self, b: Bytes, left: bool) -> Option<Bytes> {
        let Bytes::Concat(a, b) = b else { return None };
        Some(if left { *a } else { *b })
    }
    fn hash(&self, b: Bytes) -> Bytes {
        Bytes::Hash(Box::new(b))
    }
    fn vk(&self, k: Bytes) -> Bytes {
        Bytes::VerificationKey(Box::new(k))
    }
    fn sign(&self, k: Bytes, n: Bytes, m: Bytes) -> Bytes {
        Bytes::Signature {
            key: Box::new(k),
            nonce: Box::new(n),
            message: Box::new(m),
        }
    }
}

impl<P> Crypto for Trace<P> {
    type Bytes = Bytes;
    fn hash_node(&self, node: Node<Bytes>) -> Bytes {
        match node {
            Node::Empty => hash_node(0, empty()),
            Node::Leaf(x) => hash_node(1, x),
            Node::Internal(l, r) => hash_node(2, field(l, r)),
        }
    }
    fn sign(&self, key: &Bytes, nonce: &Bytes, message: &Bytes) -> Bytes {
        Bytes::Signature {
            key: Box::new(key.clone()),
            nonce: Box::new(nonce.clone()),
            message: Box::new(message.clone()),
        }
    }
    fn verify(&self, vk: &Bytes, message: &Bytes, signature: &Bytes) -> bool {
        let Bytes::VerificationKey(vk) = vk else {
            return false;
        };
        let Bytes::Signature {
            key, message: m, ..
        } = signature
        else {
            return false;
        };
        **vk == **key && **m == *message
    }
}

impl<P> Codec for Trace<P> {
    fn encode_tbs(&self, root: &Bytes, length: usize) -> Bytes {
        field(root.clone(), nat(&Count::from_usize(length), empty()))
    }
    fn encode_signed_root(&self, s: &SignedRoot<Bytes>) -> Bytes {
        field(
            s.root.clone(),
            nat(
                &Count::from_usize(s.length),
                field(s.signature.clone(), empty()),
            ),
        )
    }
    fn decode_signed_root(&self, wire: &Bytes) -> Option<SignedRoot<Bytes>> {
        let Some((root, rest)) = read_field(wire) else {
            return None;
        };
        let Some((length, rest)) = read_usize(rest) else {
            return None;
        };
        let Some((signature, end)) = read_field(rest) else {
            return None;
        };
        if !(*end == empty()) {
            return None;
        }
        Some(SignedRoot {
            root: root.clone(),
            length,
            signature: signature.clone(),
        })
    }
    fn encode_opening(&self, o: &Opening<Bytes>) -> Bytes {
        field(
            o.element.clone(),
            nat(&Count::from_usize(o.index), fields(&o.path)),
        )
    }
    fn decode_opening(&self, wire: &Bytes) -> Option<Opening<Bytes>> {
        let Some((element, rest)) = read_field(wire) else {
            return None;
        };
        let Some((index, path)) = read_usize(rest) else {
            return None;
        };
        let Some(path) = read_fields(path) else {
            return None;
        };
        Some(Opening {
            element: element.clone(),
            index,
            path,
        })
    }
}

impl<P: Name> Env<P> for Trace<P> {
    fn receive(&self, handle: usize) -> Option<Bytes> {
        match receive(self, handle) {
            Some(b) => Some(b.clone()),
            None => None,
        }
    }
    fn public_key(&self, server: &P, handle: usize) -> Option<Bytes> {
        match self.entries.get(handle) {
            Some(Entry::PublicKey(owner, vk)) if *owner == *server => Some(vk.clone()),
            _ => None,
        }
    }
    fn private_key(&self, server: &P, handle: usize) -> Option<Bytes> {
        match self.entries.get(handle) {
            Some(Entry::SecretKey(owner, sk)) if *owner == *server => Some(sk.clone()),
            _ => None,
        }
    }
    fn load(&self, server: &P, handle: usize) -> Option<Vec<Bytes>> {
        match self.entries.get(handle) {
            Some(Entry::State(owner, elements)) if *owner == *server => Some(elements.clone()),
            _ => None,
        }
    }
    fn random(&mut self, len: usize) -> Bytes {
        fresh(self, len)
    }
    fn send(&mut self, message: Bytes) {
        self.entries.push(Entry::Network(message));
    }
    fn store(&mut self, server: &P, elements: Vec<Bytes>) {
        self.entries.push(Entry::State(server.clone(), elements));
    }
    fn log_authenticated(&mut self, server: &P, element: &Bytes) {
        self.entries
            .push(Entry::ServerAuthenticated(server.clone(), element.clone()));
    }
    fn log_accept(&mut self, server: &P, element: &Bytes) {
        self.entries
            .push(Entry::ClientAccept(server.clone(), element.clone()));
    }
}

fn fresh<P>(trace: &mut Trace<P>, len: usize) -> Bytes {
    let b = Bytes::Random {
        time: trace.entries.len(),
        len,
    };
    trace.entries.push(Entry::Random(len));
    b
}

impl<P: Name> super::Execution<P> for Trace<P> {
    fn empty() -> Self {
        Trace {
            entries: Vec::new(),
        }
    }
    fn send_recipe(&mut self, recipe: &Recipe) {
        if let Some(b) = derive(self, recipe) {
            self.entries.push(Entry::Network(b));
        }
    }
    fn publish_random(&mut self, len: usize) {
        let b = fresh(self, len);
        self.entries.push(Entry::Network(b));
    }
    fn generate_key(&mut self, server: &P) {
        let sk = fresh(self, 32);
        let vk = Bytes::VerificationKey(Box::new(sk.clone()));
        self.entries.push(Entry::Network(vk.clone()));
        self.entries.push(Entry::PublicKey(server.clone(), vk));
        self.entries.push(Entry::SecretKey(server.clone(), sk));
    }
    fn compromise_key(&mut self, handle: usize) {
        let (server, sk) = match self.entries.get(handle) {
            Some(Entry::SecretKey(server, sk)) => (server.clone(), sk.clone()),
            _ => return,
        };
        let leak = field(Bytes::Literal(server.bytes()), sk.clone());
        self.entries.push(Entry::KeyCompromised(server, sk));
        self.entries.push(Entry::Network(leak));
    }
    fn compromise_state(&mut self, handle: usize) {
        let (server, elements) = match self.entries.get(handle) {
            Some(Entry::State(server, elements)) => (server.clone(), elements.clone()),
            _ => return,
        };
        let leak = field(Bytes::Literal(server.bytes()), fields(&elements));
        self.entries.push(Entry::StateCompromised(server, elements));
        self.entries.push(Entry::Network(leak));
    }
}

impl<P: Name> History<P> for Trace<P> {
    fn event(&self, time: usize) -> Event<P, Bytes> {
        match self.entries.get(time) {
            Some(Entry::KeyCompromised(server, _)) => Event::KeyCompromised {
                server: server.clone(),
            },
            Some(Entry::ServerAuthenticated(server, element)) => Event::ServerAuthenticated {
                server: server.clone(),
                element: element.clone(),
            },
            Some(Entry::ClientAccept(server, element)) => Event::ClientAccept {
                server: server.clone(),
                element: element.clone(),
            },
            _ => Event::Other,
        }
    }
}

#[cfg(not(hax))]
pub type Server = String;

#[cfg(not(hax))]
pub type Action = super::Action<Server>;

/// Execute each action, retaining the trace prefix of a failed action.
#[cfg(not(hax))]
pub fn run(actions: &[Action]) -> Vec<Entry<Server>> {
    super::execute::<Trace<Server>, _>(actions).entries
}

/// Evaluate the authentication statement on an execution from the empty trace.
#[cfg(not(hax))]
pub fn check(actions: &[Action], server: &str, element: &Bytes, time: usize) -> bool {
    super::client_authentication::<Trace<Server>, _>(actions, &server.to_owned(), element, time)
}

#[cfg(test)]
mod tests {
    use super::super::roles;
    use super::*;

    fn lit(data: &[u8]) -> Bytes {
        Bytes::Literal(data.to_vec())
    }
    fn server() -> Server {
        "server".into()
    }
    fn empty_trace() -> Trace<Server> {
        Trace {
            entries: Vec::new(),
        }
    }
    fn root(elements: &[Bytes]) -> Option<Bytes> {
        Some(roles::root(&empty_trace(), elements))
    }
    fn opening(elements: &[Bytes], index: usize) -> Option<Bytes> {
        roles::open(&empty_trace(), elements, index)
    }

    fn accept(signed_root: usize, opening: usize) -> Action {
        Action::CheckInclusion {
            server: server(),
            key: 2,
            signed_root,
            opening,
        }
    }

    #[test]
    fn honest_odd_tree_and_replay() {
        let mut actions = vec![Action::GenerateKey(server())];
        for n in 0..5 {
            actions.push(Action::Send(Recipe::Literal(vec![n])));
        }
        actions.push(Action::Authenticate {
            server: server(),
            messages: vec![4, 5, 6, 7, 8],
            key: 3,
        });
        // Authentication events 9..14, nonce 14, signed root 15, state 16.
        actions.push(Action::ProveInclusion {
            server: server(),
            state: 16,
            index: 4,
        });
        actions.push(accept(15, 17));
        actions.push(accept(15, 17));
        let trace = run(&actions);
        assert_eq!(trace.len(), 20);
        for time in [18, 19] {
            assert!(
                matches!(&trace[time], Entry::ClientAccept(s,e) if s == "server" && *e == lit(&[4]))
            );
            assert!(check(&actions, "server", &lit(&[4]), time));
        }
        // A literal cannot parse as a signed root.
        actions.push(accept(4, 17));
        assert_eq!(run(&actions).len(), 20);
    }

    // Build a public symbolic term using only literals and public operations.
    // The key for the forged signature is obtained from the compromise message.
    fn forged(b: Bytes, key: &Recipe) -> Recipe {
        match b {
            Bytes::Literal(data) => Recipe::Literal(data),
            Bytes::Concat(a, b) => {
                Recipe::Concat(Box::new(forged(*a, key)), Box::new(forged(*b, key)))
            }
            Bytes::Hash(x) => Recipe::Hash(Box::new(forged(*x, key))),
            Bytes::Signature { message, .. } => Recipe::Sign(
                Box::new(key.clone()),
                Box::new(Recipe::Literal(vec![])),
                Box::new(forged(*message, key)),
            ),
            _ => panic!("unexpected term in public message"),
        }
    }

    #[test]
    fn compromised_key_can_sign_an_unauthenticated_element() {
        let e = lit(b"new");
        let leaked = Recipe::Right(Box::new(Recipe::Right(Box::new(Recipe::Receive(5)))));
        let digest = root(std::slice::from_ref(&e)).unwrap();
        let sig = Bytes::Signature {
            key: Box::new(empty()),
            nonce: Box::new(empty()),
            message: Box::new(field(digest.clone(), nat(&Count::from_usize(1), empty()))),
        };
        let wire = field(digest, nat(&Count::from_usize(1), field(sig, empty())));
        let mut actions = vec![
            Action::GenerateKey(server()),
            Action::CompromiseKey(3),
            Action::Send(forged(wire, &leaked)),
            Action::Send(forged(
                opening(std::slice::from_ref(&e), 0).unwrap(),
                &leaked,
            )),
            accept(6, 7),
        ];
        assert!(matches!(&run(&actions)[8],Entry::ClientAccept(_,b) if *b==e));
        assert!(check(&actions, "server", &e, 8));
        // Same element and empty path would reconstruct the same singleton root.
        actions.push(Action::Send(forged(
            field(e, nat(&Count::from_usize(1), empty())),
            &leaked,
        )));
        actions.push(accept(6, 9));
        assert_eq!(run(&actions).len(), 10);
    }

    #[test]
    fn forged_signature_requires_the_registered_key_and_exact_signed_payload() {
        let e = lit(b"new");
        let digest = root(std::slice::from_ref(&e)).unwrap();
        let tbs = field(digest.clone(), nat(&Count::from_usize(1), empty()));
        let leaked = Recipe::Right(Box::new(Recipe::Right(Box::new(Recipe::Receive(5)))));
        for (key, payload) in [(Recipe::Literal(vec![]), tbs), (leaked, lit(b"other"))] {
            let sig = Bytes::Signature {
                key: Box::new(empty()),
                nonce: Box::new(empty()),
                message: Box::new(payload),
            };
            let wire = field(
                digest.clone(),
                nat(&Count::from_usize(1), field(sig, empty())),
            );
            let actions = [
                Action::GenerateKey(server()),
                Action::CompromiseKey(3),
                Action::Send(forged(wire, &key)),
                Action::Send(forged(opening(std::slice::from_ref(&e), 0).unwrap(), &key)),
                accept(6, 7),
            ];
            let trace = run(&actions);
            assert!(matches!(trace.last(), Some(Entry::Network(_))));
            assert_eq!(trace.len(), 8);
        }
    }

    /// The previous `u128` encoding, as a reference for small numbers.
    fn nat_u128(mut n: u128, suffix: Bytes) -> Bytes {
        let mut result = Bytes::pair(word((n & 0x7fff_ffff) as u32), suffix);
        n >>= 31;
        while n != 0 {
            result = Bytes::pair(word((n as u32 & 0x7fff_ffff) | 0x8000_0000), result);
            n >>= 31;
        }
        result
    }

    fn count_u128(n: u128) -> Count {
        if n == 0 {
            Count::Zero
        } else {
            Count::group((n & 0x7fff_ffff) as u32, count_u128(n >> 31))
        }
    }

    #[test]
    fn counts_encode_like_comparse_and_do_not_overflow() {
        let samples = [
            0,
            1,
            0x7fff_ffff,
            0x8000_0000,
            1 << 62,
            u64::MAX as u128,
            u128::MAX - 1,
            u128::MAX,
        ];
        for n in samples {
            let c = count_u128(n);
            let wire = nat(&c, lit(b"tail"));
            assert_eq!(wire, nat_u128(n, lit(b"tail")));
            let (back, rest) = read_nat(&wire).unwrap();
            assert_eq!(back, c);
            assert_eq!(*rest, lit(b"tail"));
            assert_eq!(c.to_usize(), usize::try_from(n).ok());
        }
        for a in samples {
            for b in [0, 1, 0x7fff_ffff, u64::MAX as u128] {
                if let Some(sum) = a.checked_add(b) {
                    assert_eq!(
                        Count::add(&count_u128(a), &count_u128(b), 0),
                        count_u128(sum)
                    );
                }
            }
        }
        // Past 2^128: double usize::MAX 70 times, then halve back by parsing.
        let mut big = Count::from_usize(usize::MAX);
        for _ in 0..70 {
            big = Count::add(&big, &big, 0);
        }
        assert_eq!(big.to_usize(), None);
        let (back, _) = read_nat(&nat(&big, empty())).unwrap();
        assert_eq!(back, big);
        // A leading zero group is not canonical.
        let padded = Bytes::pair(word(0x8000_0000), nat(&Count::from_usize(5), empty()));
        assert!(read_nat(&padded).is_none());
    }

    #[test]
    fn entries_record_random_lengths_and_leaked_elements() {
        let actions = [
            Action::GenerateKey(server()),
            Action::Send(Recipe::Literal(vec![1])),
            Action::Authenticate {
                server: server(),
                messages: vec![4],
                key: 3,
            },
            Action::CompromiseState(8),
            Action::Random(7),
        ];
        let trace = run(&actions);
        assert_eq!(trace.len(), 13);
        assert_eq!(super::super::max_entries(&actions), Some(13));
        assert!(matches!(trace[0], Entry::Random(32)));
        assert!(matches!(trace[6], Entry::Random(32)));
        assert!(
            matches!(&trace[9], Entry::StateCompromised(s, es) if s == "server" && *es == [lit(&[1])])
        );
        assert!(matches!(trace[11], Entry::Random(7)));
    }

    #[test]
    fn witnesses_must_match_and_strictly_precede_acceptance() {
        let e = lit(b"element");
        let entries = vec![
            Entry::StateCompromised(server(), vec![e.clone()]),
            Entry::KeyCompromised("elsewhere".into(), empty()),
            Entry::ServerAuthenticated(server(), empty()),
            Entry::ServerAuthenticated("elsewhere".into(), e.clone()),
            Entry::ClientAccept(server(), e.clone()),
            Entry::KeyCompromised(server(), empty()),
            Entry::ServerAuthenticated(server(), e.clone()),
        ];
        let trace = Trace { entries };
        assert!(!crate::merkle_authentication::check_history(
            &trace,
            &server(),
            &e,
            4
        ));
        assert!(crate::merkle_authentication::check_history(
            &trace,
            &server(),
            &e,
            usize::MAX
        ));
    }

    #[test]
    fn failed_authentication_retains_events_already_logged() {
        let trace = run(&[
            Action::Send(Recipe::Literal(vec![1])),
            Action::Authenticate {
                server: server(),
                messages: vec![0, 50],
                key: 23,
            },
        ]);
        assert!(
            matches!(&trace[..],[Entry::Network(_), Entry::ServerAuthenticated(_,e)] if *e==lit(&[1]))
        );
    }
}
