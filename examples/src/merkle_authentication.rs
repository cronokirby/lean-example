//! Symbolic client authentication for signed Merkle roots in the "MerkleTree PKI".
//! Trace positions count all entries, including network and private state.
//! The network can replay messages and construct terms from anything it knows.
//! Hashes and signatures are symbolic constructors. Only concatenations can
//! be split. Fresh values are identified by their position in the trace.
//!
//! The audit starts with `client_authentication`, `check_history`, and `classify`
//! below. The roles in `roles.rs` are Rust functions over the `Crypto`, `Codec`
//! and `Env` traits, and `native.rs` implements those traits. Lean proves the
//! contract for exactly this native instance, the one that `check` runs.
//! Hash-node tags separate empty trees, leaves, and internal nodes. A server
//! signs the root together with the leaf count under its registered key.
//!
//! Symbolic byte strings compare by constructor and contents. Hashes and
//! verification keys are unary constructors. Signatures contain a signing key,
//! fresh nonce and message. Verification checks the message and the public key
//! derived from the signing key. The attacker can build these terms only from
//! values it knows. Receiving a network handle reveals its message, while
//! private keys and stored element lists require their own typed state handles.
//! A compromise publishes that state and records the owner before publication.

mod native;
mod roles;
#[cfg(not(hax))]
pub use native::{Bytes, Entry, Server, check, run};
use roles::Env;
pub use roles::Recipe;

/// Observations of one server and element at a single trace position.
/// Every entry, including an unrelated one, occupies one position.
#[derive(Clone, Copy)]
pub enum Observation {
    Other,
    Authenticated,
    KeyCompromised,
    Accepted,
}

/// The protocol event or key compromise at one trace position. Every entry,
/// including an unrelated one, occupies one position.
enum Event<Participant, Term> {
    Other,
    ServerAuthenticated {
        server: Participant,
        element: Term,
    },
    ClientAccept {
        server: Participant,
        element: Term,
    },
    /// Compromise of a MerkleTree PKI signing key owned by `server`.
    KeyCompromised {
        server: Participant,
    },
}

/// What one event means for the queried server and element. `==` must
/// decide equality of servers and of elements.
fn classify<Participant: PartialEq, Term: PartialEq>(
    event: Event<Participant, Term>,
    server: &Participant,
    element: &Term,
) -> Observation {
    match event {
        Event::KeyCompromised { server: owner } => {
            if owner == *server {
                Observation::KeyCompromised
            } else {
                Observation::Other
            }
        }
        Event::ServerAuthenticated {
            server: s,
            element: e,
        } => {
            if s == *server && e == *element {
                Observation::Authenticated
            } else {
                Observation::Other
            }
        }
        Event::ClientAccept {
            server: s,
            element: e,
        } => {
            if s == *server && e == *element {
                Observation::Accepted
            } else {
                Observation::Other
            }
        }
        Event::Other => Observation::Other,
    }
}

/// The environment of the roles, with read access to its events one
/// position at a time. Positions beyond the end of the trace yield `Other`.
trait History<Participant>: Env<Participant> {
    fn event(&self, time: usize) -> Event<Participant, Self::Bytes>;
}

/// If the client accepts at time t, the same server previously authenticated
/// this element or one of that server's MerkleTree PKI keys was compromised.
fn check_history<H: History<Participant>, Participant: PartialEq>(
    history: &H,
    server: &Participant,
    element: &H::Bytes,
    time: usize,
) -> bool {
    if !matches!(
        classify(history.event(time), server, element),
        Observation::Accepted
    ) {
        return true;
    }
    let mut i = time;
    while i > 0 {
        i -= 1;
        match classify(history.event(i), server, element) {
            Observation::Authenticated | Observation::KeyCompromised => return true,
            _ => {}
        }
    }
    false
}

/// Handles name entries by their absolute position. Actions may be repeated
/// and interleaved for arbitrary servers and independently generated keys.
pub enum Action<Participant> {
    /// Evaluate an attacker recipe and publish its result on success.
    Send(Recipe),
    /// Generate fresh bytes of the requested length and publish them.
    Random(usize),
    /// Generate a fresh 32-byte signing key, publish its verification key,
    /// and register the public and private key entries for this server.
    GenerateKey(Participant),
    /// Log compromise of the stored private key and publish the leaked state.
    CompromiseKey(usize),
    /// Log compromise of an element list and publish it.
    CompromiseState(usize),
    Authenticate {
        server: Participant,
        messages: Vec<usize>,
        key: usize,
    },
    ProveInclusion {
        server: Participant,
        state: usize,
        index: usize,
    },
    CheckInclusion {
        server: Participant,
        signed_root: usize,
        opening: usize,
        key: usize,
    },
}

/// The attacker's operations on the MerkleTree PKI symbolic trace. The honest
/// roles change the trace only through `Env`. Failed operations retain
/// entries already produced. Only the runner can choose which operation runs.
trait Execution<Participant>: History<Participant> + Sized {
    fn empty() -> Self;
    fn send_recipe(&mut self, recipe: &Recipe);
    fn publish_random(&mut self, len: usize);
    fn generate_key(&mut self, server: &Participant);
    fn compromise_key(&mut self, key: usize);
    fn compromise_state(&mut self, state: usize);
}

/// The number of trace entries that `execute` writes at most, or `None` if
/// it exceeds `usize::MAX`.
#[cfg_attr(not(hax), allow(dead_code))]
#[allow(clippy::question_mark)]
fn max_entries<Participant>(actions: &[Action<Participant>]) -> Option<usize> {
    let mut total: usize = 0;
    let mut i = 0;
    while i < actions.len() {
        let entries = match &actions[i] {
            Action::Send(_) | Action::ProveInclusion { .. } | Action::CheckInclusion { .. } => 1,
            Action::Random(_) | Action::CompromiseKey(_) | Action::CompromiseState(_) => 2,
            Action::GenerateKey(_) => 4,
            Action::Authenticate { messages, .. } => {
                let Some(entries) = messages.len().checked_add(3) else {
                    return None;
                };
                entries
            }
        };
        let Some(next) = total.checked_add(entries) else {
            return None;
        };
        total = next;
        i += 1;
    }
    Some(total)
}

/// Trace positions are `usize` values, so every position of the trace that
/// `execute` writes must fit in a `usize`.
#[cfg_attr(not(hax), allow(dead_code))]
fn trace_fits<Participant>(actions: &[Action<Participant>]) -> bool {
    max_entries(actions).is_some()
}

/// Run each action in order. A role that fails keeps the entries it wrote.
fn execute<World: Execution<Participant>, Participant>(actions: &[Action<Participant>]) -> World {
    let mut trace = World::empty();
    let mut i = 0;
    while i < actions.len() {
        match &actions[i] {
            Action::Send(r) => trace.send_recipe(r),
            Action::Random(n) => trace.publish_random(*n),
            Action::GenerateKey(s) => trace.generate_key(s),
            Action::CompromiseKey(h) => trace.compromise_key(*h),
            Action::CompromiseState(h) => trace.compromise_state(*h),
            Action::Authenticate {
                server,
                messages,
                key,
            } => {
                let _ = roles::authenticate(&mut trace, server, messages, *key);
            }
            Action::ProveInclusion {
                server,
                state,
                index,
            } => {
                let _ = roles::prove_inclusion(&mut trace, server, *state, *index);
            }
            Action::CheckInclusion {
                server,
                signed_root,
                opening,
                key,
            } => {
                let _ = roles::check_inclusion(&mut trace, server, *signed_root, *opening, *key);
            }
        }
        i += 1;
    }
    trace
}

/// On execution from the empty trace, every acceptance of this element for
/// this server has a matching authentication or a prior compromise of any
/// long-term signing key of this server in the MerkleTree PKI. `execute`
/// runs the Rust roles on the trace. The precondition requires that the
/// positions of the trace fit in `usize`.
///
/// Lean proves this contract for the native instance that `check` runs:
/// `World` is `native::Trace<String>` and `World::Bytes` is `native::Bytes`.
/// The only Lean definitions in the statement model `String`: `clone` returns
/// its input, `==` decides equality, and `Name::bytes` gives the UTF-8 bytes.
/// The theorem says nothing about other instances.
#[cfg_attr(hax, hax_lib::requires(trace_fits(actions)))]
#[cfg_attr(hax, hax_lib::ensures(|result| result))]
fn client_authentication<World: Execution<Participant>, Participant: PartialEq>(
    actions: &[Action<Participant>],
    server: &Participant,
    element: &World::Bytes,
    time: usize,
) -> bool {
    let trace = execute::<World, Participant>(actions);
    check_history(&trace, server, element, time)
}
