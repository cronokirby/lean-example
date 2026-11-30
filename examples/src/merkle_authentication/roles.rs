//! The honest roles as Rust functions. Each role has a pure core and a
//! driver. A core computes messages from values. A driver reads from and
//! writes to the environment and calls the core. Lean proves that each driver,
//! with the native environment of `native.rs`, gives the trace of the dylean
//! role.
//!
//! `Crypto` and `Codec` are black boxes for hashing, signing, verification
//! and wire formats. `Env` is the trace: network, key store, state store and
//! protocol events. A driver that fails keeps the entries it already wrote.
//!
//! Counts are `usize`. A decoder or `Env::load` returns `None` for a count
//! that does not fit, so the client and prover then fail before they write.
//! dylean has no such bound, and this is the only difference from its roles.

// Explicit matches, length tests and subtractions translate directly to the
// Aeneas models.
#![allow(
    clippy::question_mark,
    clippy::len_zero,
    clippy::implicit_saturating_sub
)]

/// A Merkle tree node before it is hashed.
pub enum Node<B> {
    Empty,
    Leaf(B),
    Internal(B, B),
}

pub trait Crypto {
    type Bytes: Clone + PartialEq;
    /// Hash the encoding of a tree node.
    fn hash_node(&self, node: Node<Self::Bytes>) -> Self::Bytes;
    fn sign(&self, key: &Self::Bytes, nonce: &Self::Bytes, message: &Self::Bytes) -> Self::Bytes;
    /// Check a signature with a verification key.
    fn verify(&self, key: &Self::Bytes, message: &Self::Bytes, signature: &Self::Bytes) -> bool;
}

/// The root and leaf count that the server signs, with the signature.
pub struct SignedRoot<B> {
    pub root: B,
    pub length: usize,
    pub signature: B,
}

/// An element, its zero-based index and its sibling roots, root first.
pub struct Opening<B> {
    pub element: B,
    pub index: usize,
    pub path: Vec<B>,
}

pub trait Codec: Crypto {
    /// The bytes that the server signs.
    fn encode_tbs(&self, root: &Self::Bytes, length: usize) -> Self::Bytes;
    fn encode_signed_root(&self, signed: &SignedRoot<Self::Bytes>) -> Self::Bytes;
    /// `None` if `wire` is not a signed root, or if its leaf count does not
    /// fit in a `usize`.
    fn decode_signed_root(&self, wire: &Self::Bytes) -> Option<SignedRoot<Self::Bytes>>;
    fn encode_opening(&self, opening: &Opening<Self::Bytes>) -> Self::Bytes;
    /// `None` if `wire` is not an opening, or if its index or path length
    /// does not fit in a `usize`.
    fn decode_opening(&self, wire: &Self::Bytes) -> Option<Opening<Self::Bytes>>;
}

/// Handles are trace positions. A lookup fails if the entry at the handle
/// has the wrong type or belongs to a different server.
pub trait Env<Participant>: Codec {
    fn receive(&self, handle: usize) -> Option<Self::Bytes>;
    fn public_key(&self, server: &Participant, handle: usize) -> Option<Self::Bytes>;
    fn private_key(&self, server: &Participant, handle: usize) -> Option<Self::Bytes>;
    /// The stored elements. `None` also if there are more than `usize::MAX`.
    fn load(&self, server: &Participant, handle: usize) -> Option<Vec<Self::Bytes>>;
    fn random(&mut self, len: usize) -> Self::Bytes;
    fn send(&mut self, message: Self::Bytes);
    fn store(&mut self, server: &Participant, elements: Vec<Self::Bytes>);
    fn log_authenticated(&mut self, server: &Participant, element: &Self::Bytes);
    fn log_accept(&mut self, server: &Participant, element: &Self::Bytes);
}

/// The largest power of two that is less than `n`, or 1 if there is none.
fn split_width(n: usize) -> usize {
    let mut k = 1;
    while k < n && k < n - k {
        k *= 2;
    }
    k
}

/// The root of the tree with these leaves. The first `split_width` leaves
/// go to the left subtree.
pub fn root<C: Crypto>(crypto: &C, elements: &[C::Bytes]) -> C::Bytes {
    let node = if elements.len() == 0 {
        Node::Empty
    } else if elements.len() == 1 {
        Node::Leaf(elements[0].clone())
    } else {
        let k = split_width(elements.len());
        let left = root(crypto, &elements[..k]);
        let right = root(crypto, &elements[k..]);
        Node::Internal(left, right)
    };
    crypto.hash_node(node)
}

/// The sibling roots on the path to leaf `index`, root first.
/// Requires `index < elements.len()`.
fn inclusion_path<C: Crypto>(crypto: &C, elements: &[C::Bytes], index: usize) -> Vec<C::Bytes> {
    let mut path = Vec::new();
    let mut elements = elements;
    let mut index = index;
    while elements.len() > 1 {
        let k = split_width(elements.len());
        if index < k {
            path.push(root(crypto, &elements[k..]));
            elements = &elements[..k];
        } else {
            path.push(root(crypto, &elements[..k]));
            elements = &elements[k..];
            index -= k;
        }
    }
    path
}

/// The root that `path` gives for `leaf` at `index` of `length` leaves.
fn path_root<C: Crypto>(
    crypto: &C,
    path: &[C::Bytes],
    leaf: &C::Bytes,
    index: usize,
    length: usize,
) -> C::Bytes {
    let node = if path.len() == 0 {
        Node::Leaf(leaf.clone())
    } else {
        let k = split_width(length);
        if index < k {
            let inner = path_root(crypto, &path[1..], leaf, index, k);
            Node::Internal(inner, path[0].clone())
        } else {
            let rest = if length > k { length - k } else { 0 };
            let inner = path_root(crypto, &path[1..], leaf, index - k, rest);
            Node::Internal(path[0].clone(), inner)
        }
    };
    crypto.hash_node(node)
}

/// Server core: sign the root and leaf count and encode the result.
pub fn sign_root<C: Codec>(
    crypto: &C,
    elements: &[C::Bytes],
    key: &C::Bytes,
    nonce: &C::Bytes,
) -> C::Bytes {
    let root = root(crypto, elements);
    let length = elements.len();
    let signature = crypto.sign(key, nonce, &crypto.encode_tbs(&root, length));
    crypto.encode_signed_root(&SignedRoot {
        root,
        length,
        signature,
    })
}

/// Prover core: the encoded opening for `index`, if `index` is in range.
pub fn open<C: Codec>(crypto: &C, elements: &[C::Bytes], index: usize) -> Option<C::Bytes> {
    if index >= elements.len() {
        return None;
    }
    let opening = Opening {
        element: elements[index].clone(),
        index,
        path: inclusion_path(crypto, elements, index),
    };
    Some(crypto.encode_opening(&opening))
}

/// Client core: the element, if the signature verifies with `key`, the path
/// gives the signed root, and the index is less than the signed leaf count.
pub fn accept<C: Codec>(
    crypto: &C,
    key: &C::Bytes,
    signed_root: &C::Bytes,
    opening: &C::Bytes,
) -> Option<C::Bytes> {
    let Some(signed) = crypto.decode_signed_root(signed_root) else {
        return None;
    };
    let Some(opening) = crypto.decode_opening(opening) else {
        return None;
    };
    let tbs = crypto.encode_tbs(&signed.root, signed.length);
    if !crypto.verify(key, &tbs, &signed.signature) {
        return None;
    }
    let computed = path_root(
        crypto,
        &opening.path,
        &opening.element,
        opening.index,
        signed.length,
    );
    if computed == signed.root && opening.index < signed.length {
        Some(opening.element)
    } else {
        None
    }
}

/// Server: receive and authenticate each element, then publish the signed
/// root and store the elements.
pub fn authenticate<Participant, E: Env<Participant>>(
    env: &mut E,
    server: &Participant,
    messages: &[usize],
    key: usize,
) -> Option<()> {
    let mut elements = Vec::new();
    let mut i = 0;
    while i < messages.len() {
        let Some(element) = env.receive(messages[i]) else {
            return None;
        };
        env.log_authenticated(server, &element);
        elements.push(element);
        i += 1;
    }
    let Some(signing_key) = env.private_key(server, key) else {
        return None;
    };
    let nonce = env.random(32);
    let signed_root = sign_root(env, &elements, &signing_key, &nonce);
    env.send(signed_root);
    env.store(server, elements);
    Some(())
}

/// Prover: send the opening for `index` from the stored elements.
pub fn prove_inclusion<Participant, E: Env<Participant>>(
    env: &mut E,
    server: &Participant,
    state: usize,
    index: usize,
) -> Option<()> {
    let Some(elements) = env.load(server, state) else {
        return None;
    };
    let Some(opening) = open(env, &elements, index) else {
        return None;
    };
    env.send(opening);
    Some(())
}

/// Client: check an opening against a signed root with the server's key.
pub fn check_inclusion<Participant, E: Env<Participant>>(
    env: &mut E,
    server: &Participant,
    signed_root: usize,
    opening: usize,
    key: usize,
) -> Option<()> {
    let Some(verification_key) = env.public_key(server, key) else {
        return None;
    };
    let Some(signed_root) = env.receive(signed_root) else {
        return None;
    };
    let Some(opening) = env.receive(opening) else {
        return None;
    };
    let Some(element) = accept(env, &verification_key, &signed_root, &opening) else {
        return None;
    };
    env.log_accept(server, &element);
    Some(())
}

/// The attacker may use public constructors and decompose a concatenation.
/// Reading a handle succeeds only for an existing network message.
#[cfg_attr(not(hax), derive(Clone))]
pub enum Recipe {
    Receive(usize),
    Literal(Vec<u8>),
    Concat(Box<Recipe>, Box<Recipe>),
    Left(Box<Recipe>),
    Right(Box<Recipe>),
    Hash(Box<Recipe>),
    VerificationKey(Box<Recipe>),
    Sign(Box<Recipe>, Box<Recipe>, Box<Recipe>),
}

pub(crate) trait Deductions {
    type Bytes;
    fn receive(&self, handle: usize) -> Option<Self::Bytes>;
    fn literal(&self, data: &[u8]) -> Self::Bytes;
    fn concat(&self, left: Self::Bytes, right: Self::Bytes) -> Self::Bytes;
    fn split(&self, input: Self::Bytes, left: bool) -> Option<Self::Bytes>;
    fn hash(&self, input: Self::Bytes) -> Self::Bytes;
    fn vk(&self, key: Self::Bytes) -> Self::Bytes;
    fn sign(&self, key: Self::Bytes, nonce: Self::Bytes, message: Self::Bytes) -> Self::Bytes;
}

pub(crate) fn derive<D: Deductions>(world: &D, r: &Recipe) -> Option<D::Bytes> {
    match r {
        Recipe::Receive(h) => world.receive(*h),
        Recipe::Literal(b) => Some(world.literal(b)),
        Recipe::Concat(a, b) => {
            let Some(a) = derive(world, a) else {
                return None;
            };
            let Some(b) = derive(world, b) else {
                return None;
            };
            Some(world.concat(a, b))
        }
        Recipe::Left(x) | Recipe::Right(x) => {
            let Some(x) = derive(world, x) else {
                return None;
            };
            world.split(x, matches!(r, Recipe::Left(_)))
        }
        Recipe::Hash(x) => {
            let Some(x) = derive(world, x) else {
                return None;
            };
            Some(world.hash(x))
        }
        Recipe::VerificationKey(x) => {
            let Some(x) = derive(world, x) else {
                return None;
            };
            Some(world.vk(x))
        }
        Recipe::Sign(k, n, m) => {
            let Some(k) = derive(world, k) else {
                return None;
            };
            let Some(n) = derive(world, n) else {
                return None;
            };
            let Some(m) = derive(world, m) else {
                return None;
            };
            Some(world.sign(k, n, m))
        }
    }
}
