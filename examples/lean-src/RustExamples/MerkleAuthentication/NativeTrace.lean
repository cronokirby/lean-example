module

public import RustExamples.MerkleAuthentication.NativeCodec
import all RustExamples.MerkleAuthentication.NativeBytes
import all RustExamples.MerkleAuthentication.NativeCodec
import all Examples.MerkleTree.Specification
import all Examples.MerkleTree.Instance
import all DY.Trace.Monad
import all DY.Trace.Basic
import all DY.Trace.Manipulation
import all DY.Actions.Network
import all DY.Actions.Random
import all DY.Actions.ProtocolEvent
import all DY.Actions.PersistentGlobalState
import all DY.Actions.PersistentLocalState
import all DY.Actions.LongTermKeys

/-! The native trace and dylean's trace.

`absT` maps each native entry to the dylean entry that the matching dylean
action appends, so a vector index is a trace position. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

open DY DY.Example.MerkleTree
open Aeneas Aeneas.Std Result

namespace examples.merkle_authentication

/-- A Rust `String`: a Lean string whose UTF-8 encoding fits in `usize` bytes. -/
public abbrev RustString := { s : String // s.utf8ByteSize ≤ Usize.max }

public abbrev SKS := LongTermKeys.SecretKeyState "MerkleTree PKI"
public abbrev PKS := LongTermKeys.PublicKeyState "MerkleTree PKI"
public abbrev KeyLeak := PersistentGlobalState.Compromise.CompromiseEvent (PersistentLocalState.LocalState SKS)
public abbrev StateLeak := PersistentGlobalState.Compromise.CompromiseEvent (PersistentLocalState.LocalState ServerState)

/-- The dylean entry of a native entry. -/
public def absEntry : native.Entry RustString → ExecTrace.Entry
  | .Network b => TraceEntryHas.inj (Network.ExecEntryT.mk (absB b))
  | .Random len => TraceEntryHas.inj (Random.ExecEntryT.mk len.val)
  | .PublicKey p vk => TraceEntryHas.inj
      (PersistentGlobalState.State.ExecEntryT.mk ({ p := p.val, pk := absB vk } : PKS))
  | .SecretKey p sk => TraceEntryHas.inj
      (PersistentGlobalState.State.ExecEntryT.mk
        ({ participant := p.val, state := { sk := absB sk } } : PersistentLocalState.LocalState SKS))
  | .State p es => TraceEntryHas.inj
      (PersistentGlobalState.State.ExecEntryT.mk
        ({ participant := p.val, state := { elements := es.val.map absB } } :
          PersistentLocalState.LocalState ServerState))
  | .ServerAuthenticated p e => TraceEntryHas.inj
      (ProtocolEvent.ExecEntryT.mk (TheEvent.ServerAuthenticated p.val (absB e)))
  | .ClientAccept p e => TraceEntryHas.inj
      (ProtocolEvent.ExecEntryT.mk (TheEvent.ClientAccept p.val (absB e)))
  | .KeyCompromised p sk => TraceEntryHas.inj
      (ProtocolEvent.ExecEntryT.mk ({ state := { participant := p.val, state := { sk := absB sk } } } : KeyLeak))
  | .StateCompromised p es => TraceEntryHas.inj
      (ProtocolEvent.ExecEntryT.mk
        ({ state := { participant := p.val, state := { elements := es.val.map absB } } } : StateLeak))

/-- The dylean trace of a native trace. -/
public def absT (t : native.Trace RustString) : ExecTrace := ⟨(t.entries.val.map absEntry).toArray⟩

/-! ## Reading and writing dylean traces -/

def value {α : Type} (x : Traceful α) (tr : ExecTrace) : Option α := (x.run tr).1
def after {α : Type} (x : Traceful α) (tr : ExecTrace) : ExecTrace := (x.run tr).2.val

theorem value_bind {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) :
    value (x >>= f) tr = match value x tr with
      | some a => value (f a) (after x tr)
      | none => none := by
  simp only [value, after, Traceful.run_bind]
  split <;> simp_all

theorem after_bind {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) :
    after (x >>= f) tr = match value x tr with
      | some a => after (f a) (after x tr)
      | none => after x tr := by
  simp only [value, after, Traceful.run_bind]
  split <;> simp_all

@[simp] theorem value_pure {α : Type} (a : α) (tr : ExecTrace) : value (pure a : Traceful α) tr = some a := rfl
@[simp] theorem after_pure {α : Type} (a : α) (tr : ExecTrace) : after (pure a : Traceful α) tr = tr := rfl
@[simp] theorem value_failure {α : Type} (tr : ExecTrace) : value (failure : Traceful α) tr = none := rfl
@[simp] theorem after_failure {α : Type} (tr : ExecTrace) : after (failure : Traceful α) tr = tr := rfl
@[simp] theorem value_lift {α : Type} (x : Err α) (tr : ExecTrace) : value (monadLift x : Traceful α) tr = x := rfl
@[simp] theorem after_lift {α : Type} (x : Err α) (tr : ExecTrace) : after (monadLift x : Traceful α) tr = tr := rfl

theorem after_guard (p : Prop) [Decidable p] (tr : ExecTrace) : after (guard p : Traceful Unit) tr = tr := by
  by_cases hp : p <;> simp [guard, hp]

theorem value_guard (p : Prop) [Decidable p] (tr : ExecTrace) :
    value (guard p : Traceful Unit) tr = if p then some () else none := by
  by_cases hp : p <;> simp [guard, hp]

@[simp] theorem value_getEntry {E : Type} [ExecTraceTypes.Has E] (h : Nat) (tr : ExecTrace) :
    value (getEntry h : Traceful E) tr = tr.at? h := rfl
@[simp] theorem after_getEntry {E : Type} [ExecTraceTypes.Has E] (h : Nat) (tr : ExecTrace) :
    after (getEntry h : Traceful E) tr = tr := rfl
@[simp] theorem after_appendEntry {E : Type} [ExecTraceTypes.Has E] (e : E) (tr : ExecTrace) :
    after (appendEntry e) tr = tr.append e := rfl
@[simp] theorem value_appendEntry {E : Type} [ExecTraceTypes.Has E] (e : E) (tr : ExecTrace) :
    value (appendEntry e) tr = some tr.length := rfl

theorem absT_length (t : native.Trace RustString) : (absT t).length = t.entries.val.length := by
  simp [absT, Trace.length]

theorem at?_absT {E : Type} [ExecTraceTypes.Has E] (t : native.Trace RustString) (i : Nat) :
    ((absT t).at? i : Option E) = (t.entries.val[i]?).bind (fun e => TraceEntryHas.proj (absEntry e)) := by
  unfold Trace.at?
  split
  · rename_i h
    simp only [absT, Trace.length, List.size_toArray, List.length_map] at h
    simp [absT, Trace.at, h]
  · rename_i h
    simp only [absT, Trace.length, List.size_toArray, List.length_map] at h
    simp [List.getElem?_eq_none (by omega : t.entries.val.length ≤ i)]

theorem absT_push (t : native.Trace RustString) (e : native.Entry RustString) (v : alloc.vec.Vec _)
    (hv : v.val = t.entries.val ++ [e]) :
    absT ⟨v⟩ = ⟨(absT t).toArray.push (absEntry e)⟩ := by
  simp [absT, hv]

theorem proj_network (e : native.Entry RustString) :
    (TraceEntryHas.proj (absEntry e) : Option Network.ExecEntryT) =
      match e with | .Network b => some ⟨absB b⟩ | _ => none := by
  cases e <;> with_unfolding_all rfl

theorem proj_pk (e : native.Entry RustString) :
    (TraceEntryHas.proj (absEntry e) : Option (PersistentGlobalState.State.ExecEntryT PKS)) =
      match e with | .PublicKey p vk => some ⟨{ p := p.val, pk := absB vk }⟩ | _ => none := by
  cases e <;> with_unfolding_all rfl

theorem proj_sk (e : native.Entry RustString) :
    (TraceEntryHas.proj (absEntry e) :
      Option (PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState SKS))) =
      match e with
      | .SecretKey p sk => some ⟨{ participant := p.val, state := { sk := absB sk } }⟩
      | _ => none := by
  cases e <;> with_unfolding_all rfl

theorem proj_state (e : native.Entry RustString) :
    (TraceEntryHas.proj (absEntry e) :
      Option (PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState ServerState))) =
      match e with
      | .State p es => some ⟨{ participant := p.val, state := { elements := es.val.map absB } }⟩
      | _ => none := by
  cases e <;> with_unfolding_all rfl

theorem proj_event (e : native.Entry RustString) :
    (TraceEntryHas.proj (absEntry e) : Option (ProtocolEvent.ExecEntryT TheEvent)) =
      match e with
      | .ServerAuthenticated p x => some ⟨.ServerAuthenticated p.val (absB x)⟩
      | .ClientAccept p x => some ⟨.ClientAccept p.val (absB x)⟩
      | _ => none := by
  cases e <;> with_unfolding_all rfl

theorem proj_keyLeak (e : native.Entry RustString) :
    (TraceEntryHas.proj (absEntry e) : Option (ProtocolEvent.ExecEntryT KeyLeak)) =
      match e with
      | .KeyCompromised p sk => some ⟨{ state := { participant := p.val, state := { sk := absB sk } } }⟩
      | _ => none := by
  cases e <;> with_unfolding_all rfl

/-! ## The native instance for Rust strings -/

@[expose] public def u8 (x : UInt8) : U8 := UScalar.ofNatCore x.toNat (by simpa [UScalarTy.numBits] using x.toNat_lt)

/-- The Lean model of `Clone`, `PartialEq` and `as_bytes` for Rust strings. -/
@[expose] public def rustName : native.Name RustString where
  corecloneCloneInst := { clone := fun s => ok s }
  corecmpPartialEqInst := { eq := fun a b => ok (decide (a = b)) }
  bytes s := ok (alloc.vec.Vec.from (s.val.toByteArray.data.toList.map u8) (by simpa using s.property))

theorem literalOf_bytes (s : RustString) :
    literalOf (alloc.vec.Vec.from (s.val.toByteArray.data.toList.map u8) (by simpa using s.property)) =
      Literal.literalToBytes s.val.toByteArray := by
  have : (fun x : U8 => x.val.toUInt8) ∘ u8 = id := by
    funext x; simp [u8, UScalar.ofNatCore_val_eq, Nat.toUInt8, UInt8.ofNat_toNat]
  simp [literalOf, alloc.vec.Vec.from, alloc.vec.Vec.val, List.map_map, this]

abbrev NEnv := native.Trace.Insts.ExamplesMerkle_authenticationRolesEnvPBytes rustName

private theorem get_val {α : Type} (s : alloc.vec.Vec α) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) (alloc.vec.Vec.deref s) i = ok (s.val[i.val]?) := by
  simp [core.slice.Slice.get, alloc.vec.Vec.deref]

theorem receive_value (t : native.Trace RustString) (h : Nat) :
    value (Network.receiveMessage h) (absT t) =
      match t.entries.val[h]? with | some (.Network b) => some (absB b) | _ => none := by
  simp only [Network.receiveMessage, value_bind, value_getEntry, at?_absT]
  rcases t.entries.val[h]? with _ | e
  · simp
  · cases e <;> simp [proj_network]

theorem receive_spec (t : native.Trace RustString) (h : Usize) :
    native.Trace.Insts.ExamplesMerkle_authenticationRolesEnvPBytes.receive rustName t h ⦃ o =>
      o.map absB = value (Network.receiveMessage h.val) (absT t) ⦄ := by
  unfold native.Trace.Insts.ExamplesMerkle_authenticationRolesEnvPBytes.receive native.receive
  rw [receive_value]
  simp only [get_val, bind_ok]
  rcases t.entries.val[h.val]? with _ | e
  · simp
  · cases e <;> simp only [bind_ok] <;> try simp
    step with bytes_clone as ⟨c, hc⟩
    simp [hc]

theorem rust_eq (a b : RustString) : (a = b) ↔ a.val = b.val := Subtype.ext_iff

theorem public_key_value (t : native.Trace RustString) (p : String) (h : Nat) :
    value (LongTermKeys.getPublicKey "MerkleTree PKI" p h) (absT t) =
      match t.entries.val[h]? with
      | some (.PublicKey owner vk) => if owner.val = p then some (absB vk) else none
      | _ => none := by
  simp only [LongTermKeys.getPublicKey, PersistentGlobalState.getGlobalState, value_bind, after_bind,
    value_getEntry, after_getEntry, at?_absT]
  rcases t.entries.val[h]? with _ | e
  · simp
  · cases e <;> simp [proj_pk, value_guard, after_guard]
    split <;> simp_all

theorem public_key_spec (t : native.Trace RustString) (p : RustString) (h : Usize) :
    native.Trace.Insts.ExamplesMerkle_authenticationRolesEnvPBytes.public_key rustName t p h ⦃ o =>
      o.map absB = value (LongTermKeys.getPublicKey "MerkleTree PKI" p.val h.val) (absT t) ⦄ := by
  unfold native.Trace.Insts.ExamplesMerkle_authenticationRolesEnvPBytes.public_key
  rw [public_key_value]
  simp only [get_val, bind_ok]
  rcases t.entries.val[h.val]? with _ | e
  · simp
  · cases e <;> simp only [bind_ok] <;> try simp
    rename_i owner vk
    simp only [rustName, bind_ok]
    by_cases ho : owner = p
    · simp only [ho, decide_true, ↓reduceIte]
      step with bytes_clone as ⟨c, hc⟩
      simp [hc]
    · simp [ho, (rust_eq owner p).not.mp ho]

theorem private_key_value (t : native.Trace RustString) (p : String) (h : Nat) :
    value (LongTermKeys.getPrivateKey "MerkleTree PKI" p h) (absT t) =
      match t.entries.val[h]? with
      | some (.SecretKey owner sk) => if owner.val = p then some (absB sk) else none
      | _ => none := by
  simp only [LongTermKeys.getPrivateKey, PersistentLocalState.getLocalState,
    PersistentGlobalState.getGlobalState, value_bind, after_bind, value_getEntry, after_getEntry, at?_absT]
  rcases t.entries.val[h]? with _ | e
  · simp
  · cases e <;> simp [proj_sk, value_guard, after_guard]
    rename_i owner sk
    by_cases ho : owner.val = p <;> simp [ho]

theorem private_key_spec (t : native.Trace RustString) (p : RustString) (h : Usize) :
    native.Trace.Insts.ExamplesMerkle_authenticationRolesEnvPBytes.private_key rustName t p h ⦃ o =>
      o.map absB = value (LongTermKeys.getPrivateKey "MerkleTree PKI" p.val h.val) (absT t) ⦄ := by
  unfold native.Trace.Insts.ExamplesMerkle_authenticationRolesEnvPBytes.private_key
  rw [private_key_value]
  simp only [get_val, bind_ok]
  rcases t.entries.val[h.val]? with _ | e
  · simp
  · cases e <;> simp only [bind_ok] <;> try simp
    rename_i owner sk
    simp only [rustName, bind_ok]
    by_cases ho : owner = p
    · simp only [ho, decide_true, ↓reduceIte]
      step with bytes_clone as ⟨c, hc⟩
      simp [hc]
    · simp [ho, (rust_eq owner p).not.mp ho]

theorem load_value (t : native.Trace RustString) (p : String) (h : Nat) :
    value (PersistentLocalState.getLocalState p h : Traceful ServerState) (absT t) =
      match t.entries.val[h]? with
      | some (.State owner es) => if owner.val = p then some ⟨es.val.map absB⟩ else none
      | _ => none := by
  simp only [PersistentLocalState.getLocalState, PersistentGlobalState.getGlobalState, value_bind,
    after_bind, value_getEntry, after_getEntry, at?_absT]
  rcases t.entries.val[h]? with _ | e
  · simp
  · cases e <;> simp [proj_state, value_guard, after_guard]
    split <;> simp_all

theorem vec_clone_bytes (v : alloc.vec.Vec native.Bytes) :
    alloc.vec.CloneVec.clone native.Bytes.Insts.CoreCloneClone v ⦃ w => w = v ⦄ := by
  unfold alloc.vec.CloneVec.clone Slice.clone List.clone
  step with List.mapM_with_length_spec (l := v.slice.val) (post := fun i y => v.val[i]? = some y)
    (by intro i hi; apply WP.spec_mono (bytes_clone _); intro c hc; simp [hc, alloc.vec.Vec.val]) as ⟨l, hl⟩
  apply alloc.vec.Vec.ext
  show (Slice.from l.val _).val = v.val
  rw [Slice.from_val]
  apply List.ext_getElem (by rw [l.property]; rfl)
  intro i h1 h2
  have := hl i h1
  rw [List.getElem?_eq_getElem h2] at this
  exact (Option.some.inj this).symm

theorem load_spec (t : native.Trace RustString) (p : RustString) (h : Usize) :
    native.Trace.Insts.ExamplesMerkle_authenticationRolesEnvPBytes.load rustName t p h ⦃ o =>
      o.map (fun es => es.val.map absB) =
        (value (PersistentLocalState.getLocalState p.val h.val : Traceful ServerState) (absT t)).map
          (·.elements) ⦄ := by
  unfold native.Trace.Insts.ExamplesMerkle_authenticationRolesEnvPBytes.load
  rw [load_value]
  simp only [get_val, bind_ok]
  rcases t.entries.val[h.val]? with _ | e
  · simp
  · cases e <;> simp only [bind_ok] <;> try simp
    rename_i owner es
    simp only [rustName]
    by_cases ho : owner = p
    · simp only [ho, decide_true, ↓reduceIte, bind_ok]
      step with vec_clone_bytes as ⟨c, hc⟩
      simp [hc]
    · simp [ho, (rust_eq owner p).not.mp ho]

/-! ## Writes -/

private theorem push_spec {t : native.Trace RustString} (e : native.Entry RustString)
    (cap : t.entries.val.length < Usize.max) :
    alloc.vec.Vec.push t.entries e ⦃ v => absT ⟨v⟩ = ⟨(absT t).toArray.push (absEntry e)⟩ ∧
      v.val.length = t.entries.val.length + 1 ⦄ := by
  step with alloc.vec.Vec.push_spec t.entries e cap as ⟨v, hv⟩
  exact ⟨absT_push t e v hv, by simp [hv]⟩

theorem send_spec (t : native.Trace RustString) (m : native.Bytes) (cap : t.entries.val.length < Usize.max) :
    native.Trace.Insts.ExamplesMerkle_authenticationRolesEnvPBytes.send rustName t m ⦃ t' =>
      absT t' = after (Network.sendMessage (absB m)) (absT t) ∧
      t'.entries.val.length = t.entries.val.length + 1 ⦄ := by
  unfold native.Trace.Insts.ExamplesMerkle_authenticationRolesEnvPBytes.send
  step with push_spec _ cap as ⟨v, hv, hl⟩
  simp only [WP.spec_ok, hv, hl, and_true]
  rfl

theorem random_spec (t : native.Trace RustString) (n : Usize) (cap : t.entries.val.length < Usize.max) :
    native.Trace.Insts.ExamplesMerkle_authenticationRolesEnvPBytes.random rustName t n ⦃ b t' =>
      some (absB b) = value (Random.genRand n.val) (absT t) ∧
      absT t' = after (Random.genRand n.val) (absT t) ∧
      t'.entries.val.length = t.entries.val.length + 1 ⦄ := by
  unfold native.Trace.Insts.ExamplesMerkle_authenticationRolesEnvPBytes.random native.fresh
  step with push_spec _ cap as ⟨v, hv, hl⟩
  simp only [WP.uncurry'_pair, hl, and_true]
  refine ⟨?_, ?_⟩
  · have : value (Random.genRand n.val) (absT t) = some (Random.makeRand (absT t).length n.val) := rfl
    rw [this, absT_length]; rfl
  · rw [hv]; rfl

theorem store_spec (t : native.Trace RustString) (p : RustString) (es : alloc.vec.Vec native.Bytes)
    (cap : t.entries.val.length < Usize.max) :
    native.Trace.Insts.ExamplesMerkle_authenticationRolesEnvPBytes.store rustName t p es ⦃ t' =>
      absT t' = after (PersistentLocalState.storeLocalState p.val (⟨es.val.map absB⟩ : ServerState)) (absT t) ∧
      t'.entries.val.length = t.entries.val.length + 1 ⦄ := by
  unfold native.Trace.Insts.ExamplesMerkle_authenticationRolesEnvPBytes.store
  simp only [rustName, bind_ok]
  step with push_spec _ cap as ⟨v, hv, hl⟩
  simp only [WP.spec_ok, hv, hl, and_true]
  rfl

theorem log_authenticated_spec (t : native.Trace RustString) (p : RustString) (e : native.Bytes)
    (cap : t.entries.val.length < Usize.max) :
    native.Trace.Insts.ExamplesMerkle_authenticationRolesEnvPBytes.log_authenticated rustName t p e ⦃ t' =>
      absT t' = after (ProtocolEvent.logEvent (TheEvent.ServerAuthenticated p.val (absB e))) (absT t) ∧
      t'.entries.val.length = t.entries.val.length + 1 ⦄ := by
  unfold native.Trace.Insts.ExamplesMerkle_authenticationRolesEnvPBytes.log_authenticated
  simp only [rustName, bind_ok]
  step with bytes_clone as ⟨c, hc⟩
  step with push_spec _ cap as ⟨v, hv, hl⟩
  simp only [WP.spec_ok, hv, hl, and_true, hc]
  rfl

theorem log_accept_spec (t : native.Trace RustString) (p : RustString) (e : native.Bytes)
    (cap : t.entries.val.length < Usize.max) :
    native.Trace.Insts.ExamplesMerkle_authenticationRolesEnvPBytes.log_accept rustName t p e ⦃ t' =>
      absT t' = after (ProtocolEvent.logEvent (TheEvent.ClientAccept p.val (absB e))) (absT t) ∧
      t'.entries.val.length = t.entries.val.length + 1 ⦄ := by
  unfold native.Trace.Insts.ExamplesMerkle_authenticationRolesEnvPBytes.log_accept
  simp only [rustName, bind_ok]
  step with bytes_clone as ⟨c, hc⟩
  step with push_spec _ cap as ⟨v, hv, hl⟩
  simp only [WP.spec_ok, hv, hl, and_true, hc]
  rfl

/-! ## Attacker deductions -/

public abbrev NDed := native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes RustString

private theorem known_receive (t : native.Trace RustString) (h : Nat) (b : native.Bytes)
    (hb : t.entries.val[h]? = some (.Network b)) : (absB b).AttackerKnows (absT t) := by
  apply DY.Trace.MessageSentAt_implies_AttackerKnows (absT t) (absB b) h
  simp only [DY.Trace.MessageSentAt, at?_absT, hb, Option.bind_some, proj_network]

/-- Every term that native `derive` builds is known to the attacker. -/
theorem derive_spec (t : native.Trace RustString) (r : roles.Recipe) :
    roles.derive NDed t r ⦃ o => ∀ b, o = some b → (absB b).AttackerKnows (absT t) ⦄ := by
  induction r with
  | Receive h =>
    unfold roles.derive
    simp only [NDed, native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes,
      native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes.receive, native.receive, get_val, bind_ok]
    generalize he : t.entries.val[h.val]? = e
    rcases e with _ | e
    · simp
    cases e <;> simp only [bind_ok] <;> try simp
    rename_i m
    step with bytes_clone as ⟨c, hc⟩
    simp only [WP.spec_ok, Option.some.injEq]
    rintro b rfl
    rw [hc]; exact known_receive t h.val m he
  | Literal v =>
    unfold roles.derive
    simp only [NDed, native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes,
      native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes.literal, bind_ok]
    step with alloc.slice.Slice.to_vec_spec core.clone.CloneU8 _ (by intro x _; rfl) as ⟨w, hw⟩
    simp only [WP.spec_ok, Option.some.injEq]
    rintro b rfl
    exact Literal.attacker_knows_literalToBytes _ _
  | Concat a c iha ihc =>
    unfold roles.derive
    step with iha as ⟨o, ho⟩
    rcases o with _ | x
    · simp
    simp only
    step with ihc as ⟨o1, ho1⟩
    rcases o1 with _ | y
    · simp
    simp only [NDed, native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes,
      native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes.concat, native.Bytes.pair, bind_ok,
      WP.spec_ok, Option.some.injEq]
    rintro b rfl
    exact Concat.attacker_knows_concat _ _ _ (ho x rfl) (ho1 y rfl)
  | Left x ih =>
    unfold roles.derive
    step with ih as ⟨o, ho⟩
    rcases o with _ | y
    · simp
    simp only [NDed, native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes,
      native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes.split]
    have hk := ho y rfl
    cases y <;> simp
    rename_i l r
    have := Concat.attacker_knows_split _ (Bytes.length (absB l)) _ hk
    simp only [absB, Concat.split_concat] at this
    exact this.1
  | Right x ih =>
    unfold roles.derive
    step with ih as ⟨o, ho⟩
    rcases o with _ | y
    · simp
    simp only [NDed, native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes,
      native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes.split]
    have hk := ho y rfl
    cases y <;> simp
    rename_i l r
    have := Concat.attacker_knows_split _ (Bytes.length (absB l)) _ hk
    simp only [absB, Concat.split_concat] at this
    exact this.2
  | Hash x ih =>
    unfold roles.derive
    step with ih as ⟨o, ho⟩
    rcases o with _ | y
    · simp
    simp only [NDed, native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes,
      native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes.hash, bind_ok, WP.spec_ok,
      Option.some.injEq]
    rintro b rfl
    exact Hash.attacker_knows_hash _ _ (ho y rfl)
  | VerificationKey x ih =>
    unfold roles.derive
    step with ih as ⟨o, ho⟩
    rcases o with _ | y
    · simp
    simp only [NDed, native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes,
      native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes.vk, bind_ok, WP.spec_ok,
      Option.some.injEq]
    rintro b rfl
    exact Signature.attacker_knows_vk _ _ (ho y rfl)
  | Sign k n m ihk ihn ihm =>
    unfold roles.derive
    step with ihk as ⟨o, ho⟩
    rcases o with _ | x
    · simp
    simp only
    step with ihn as ⟨o1, ho1⟩
    rcases o1 with _ | y
    · simp
    simp only
    step with ihm as ⟨o2, ho2⟩
    rcases o2 with _ | z
    · simp
    simp only [NDed, native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes,
      native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes.sign, bind_ok, WP.spec_ok,
      Option.some.injEq]
    rintro b rfl
    exact Signature.attacker_knows_sign _ _ _ _ (ho x rfl) (ho1 y rfl) (ho2 z rfl)

/-! ## Attacker operations -/

/-- The trace after the dylean step of a reachability configuration. -/
def runStep (config : ReachabilityConfig) (input : config.Input) (tr : ExecTrace) : ExecTrace :=
  (((config.step input).2).run tr).snd.val

public abbrev NExec := native.Trace.Insts.ExamplesMerkle_authenticationExecutionPBytes rustName

theorem after_genRand (n : Usize) (tr : ExecTrace) :
    after (Random.genRand n.val) tr = ⟨tr.toArray.push (absEntry (.Random n))⟩ := rfl
theorem after_send (m : native.Bytes) (tr : ExecTrace) :
    after (Network.sendMessage (absB m)) tr = ⟨tr.toArray.push (absEntry (.Network m))⟩ := rfl
theorem value_genRand (n : Nat) (tr : ExecTrace) :
    value (Random.genRand n) tr = some (Random.makeRand tr.length n) := rfl

theorem empty_spec :
    native.Trace.Insts.ExamplesMerkle_authenticationExecutionPBytes.empty rustName ⦃ t =>
      absT t = Trace.empty ∧ t.entries.val.length = 0 ⦄ := by
  unfold native.Trace.Insts.ExamplesMerkle_authenticationExecutionPBytes.empty
  simp [absT, Trace.empty]

theorem publish_random_spec (t : native.Trace RustString) (n : Usize)
    (cap : t.entries.val.length + 2 ≤ Usize.max) :
    native.Trace.Insts.ExamplesMerkle_authenticationExecutionPBytes.publish_random rustName t n ⦃ t' =>
      absT t' = runStep Random.reachability n.val (absT t) ∧
      t'.entries.val.length ≤ t.entries.val.length + 2 ⦄ := by
  unfold native.Trace.Insts.ExamplesMerkle_authenticationExecutionPBytes.publish_random native.fresh
  step with push_spec (t := t) _ (by omega) as ⟨v, hv, hl⟩
  try simp only [bind_ok, uncurry_apply_pair]
  step with push_spec (t := ⟨v⟩) _ (by first | omega | (dsimp only at hl ⊢; omega)) as ⟨v1, hv1, hl1⟩
  refine ⟨?_, by first | omega | (dsimp only at hl hl1 ⊢; omega)⟩
  rw [hv1, hv]
  show _ = after (do let r ← Random.genRand n.val; Network.sendMessage r) (absT t)
  rw [after_bind, value_genRand, after_genRand]
  simp only [absT_length]
  rfl

theorem send_recipe_spec (t : native.Trace RustString) (r : roles.Recipe)
    (cap : t.entries.val.length + 1 ≤ Usize.max) :
    native.Trace.Insts.ExamplesMerkle_authenticationExecutionPBytes.send_recipe rustName t r ⦃ t' =>
      (absT t' = absT t ∨ ∃ b, (absB b).AttackerKnows (absT t) ∧
        absT t' = runStep Network.reachability (absB b) (absT t)) ∧
      t'.entries.val.length ≤ t.entries.val.length + 1 ⦄ := by
  unfold native.Trace.Insts.ExamplesMerkle_authenticationExecutionPBytes.send_recipe
  step with derive_spec as ⟨o, ho⟩
  rcases o with _ | b
  · simp
  simp only
  step with push_spec (t := t) _ (by omega) as ⟨v, hv, hl⟩
  refine ⟨Or.inr ⟨b, ho b rfl, ?_⟩, by simp only [hl]; omega⟩
  rw [hv]; rfl

theorem generate_key_spec (t : native.Trace RustString) (p : RustString)
    (cap : t.entries.val.length + 4 ≤ Usize.max) :
    native.Trace.Insts.ExamplesMerkle_authenticationExecutionPBytes.generate_key rustName t p ⦃ t' =>
      absT t' = runStep (LongTermKeys.generateKeyPair.reachability "MerkleTree PKI") p.val (absT t) ∧
      t'.entries.val.length ≤ t.entries.val.length + 4 ⦄ := by
  unfold native.Trace.Insts.ExamplesMerkle_authenticationExecutionPBytes.generate_key native.fresh
  step with push_spec (t := t) _ (by omega) as ⟨v, hv, hl⟩
  try simp only [bind_ok, uncurry_apply_pair]
  step with bytes_clone as ⟨c, hc⟩
  step with bytes_clone as ⟨c1, hc1⟩
  step with push_spec (t := ⟨v⟩) _ (by first | omega | (dsimp only at hl ⊢; omega)) as ⟨v1, hv1, hl1⟩
  try simp only [rustName, bind_ok]
  step with push_spec (t := ⟨v1⟩) _ (by first | omega | (dsimp only at hl hl1 ⊢; omega)) as ⟨v2, hv2, hl2⟩
  step with push_spec (t := ⟨v2⟩) _ (by first | omega | (dsimp only at hl hl1 hl2 ⊢; omega)) as ⟨v3, hv3, hl3⟩
  refine ⟨?_, by first | omega | (dsimp only at hl hl1 hl2 hl3 ⊢; omega)⟩
  rw [hv3, hv2, hv1, hv, hc1, hc]
  show _ = after (LongTermKeys.generateKeyPair "MerkleTree PKI" p.val) (absT t)
  simp only [LongTermKeys.generateKeyPair, after_bind, value_bind, value_genRand, after_genRand,
    Network.sendMessage, PersistentGlobalState.storeGlobalState, PersistentLocalState.storeLocalState,
    value_appendEntry, after_appendEntry, value_pure, after_pure, absT_length]
  rfl

/-! ## Compromise -/

open _root_.Comparse in
theorem serialize_key_leak (p : String) (sk : Bytes) :
    DY.Comparse.serialize ({ participant := p, state := { sk } } : PersistentLocalState.LocalState SKS) =
      fieldT (Literal.literalToBytes p.toByteArray) sk := by
  rw [show DY.Comparse.serialize ({ participant := p, state := { sk } } : PersistentLocalState.LocalState SKS) =
      concatPrefixes ((NonExtensibleMessageFormat.unboundedNat (Bytes := Bytes)).serialize p.utf8ByteSize ++
        [Literal.literalToBytes p.toByteArray]) sk from by with_unfolding_all rfl]
  rw [fieldT, unboundedBytes_serialize, Literal.length_literalToBytes, String.size_toByteArray]

open _root_.Comparse in
theorem serialize_state_leak (p : String) (es : List Bytes) :
    DY.Comparse.serialize ({ participant := p, state := { elements := es } } :
      PersistentLocalState.LocalState ServerState) =
      fieldT (Literal.literalToBytes p.toByteArray) (listT es) := by
  rw [show DY.Comparse.serialize ({ participant := p, state := { elements := es } } :
      PersistentLocalState.LocalState ServerState) =
      concatPrefixes ((NonExtensibleMessageFormat.unboundedNat (Bytes := Bytes)).serialize p.utf8ByteSize ++
        [Literal.literalToBytes p.toByteArray]) (listT es) from by with_unfolding_all rfl]
  rw [fieldT, unboundedBytes_serialize, Literal.length_literalToBytes, String.size_toByteArray]

theorem after_send_any (m : Bytes) (tr : ExecTrace) :
    after (Network.sendMessage m) tr = ⟨tr.toArray.push (TraceEntryHas.inj (Network.ExecEntryT.mk m))⟩ := rfl

theorem after_logEvent {E : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT E)] (e : E) (tr : ExecTrace) :
    after (ProtocolEvent.logEvent e) tr = tr.append (ProtocolEvent.ExecEntryT.mk e) := rfl

theorem runStep_compromise_key (t : native.Trace RustString) (k : Nat) :
    runStep (LongTermKeys.compromisePrivateKey.reachability "MerkleTree PKI") k (absT t) =
      match t.entries.val[k]? with
      | some (.SecretKey p sk) =>
          after (Network.sendMessage (DY.Comparse.serialize
              ({ participant := p.val, state := { sk := absB sk } } : PersistentLocalState.LocalState SKS)))
            ⟨(absT t).toArray.push (absEntry (.KeyCompromised p sk))⟩
      | _ => absT t := by
  show after (LongTermKeys.compromisePrivateKey "MerkleTree PKI" k) (absT t) = _
  simp only [LongTermKeys.compromisePrivateKey, PersistentLocalState.compromise,
    PersistentGlobalState.compromise, PersistentGlobalState.getGlobalState, after_bind, value_bind,
    value_getEntry, after_getEntry, at?_absT]
  rcases t.entries.val[k]? with _ | e
  · simp
  · cases e <;> simp [proj_sk] <;> rfl

theorem runStep_compromise_state (t : native.Trace RustString) (k : Nat) :
    runStep ServerState.compromise.reachability k (absT t) =
      match t.entries.val[k]? with
      | some (.State p es) =>
          after (Network.sendMessage (DY.Comparse.serialize
              ({ participant := p.val, state := { elements := es.val.map absB } } :
                PersistentLocalState.LocalState ServerState)))
            ⟨(absT t).toArray.push (absEntry (.StateCompromised p es))⟩
      | _ => absT t := by
  show after (ServerState.compromise k) (absT t) = _
  simp only [ServerState.compromise, PersistentLocalState.compromise,
    PersistentGlobalState.compromise, PersistentGlobalState.getGlobalState, after_bind, value_bind,
    value_getEntry, after_getEntry, at?_absT]
  rcases t.entries.val[k]? with _ | e
  · simp
  · cases e <;> simp [proj_state] <;> rfl

theorem compromise_key_spec (t : native.Trace RustString) (k : Usize)
    (cap : t.entries.val.length + 2 ≤ Usize.max) :
    native.Trace.Insts.ExamplesMerkle_authenticationExecutionPBytes.compromise_key rustName t k ⦃ t' =>
      absT t' = runStep (LongTermKeys.compromisePrivateKey.reachability "MerkleTree PKI") k.val (absT t) ∧
      t'.entries.val.length ≤ t.entries.val.length + 2 ⦄ := by
  unfold native.Trace.Insts.ExamplesMerkle_authenticationExecutionPBytes.compromise_key
  rw [runStep_compromise_key]
  simp only [get_val, bind_ok]
  rcases t.entries.val[k.val]? with _ | e
  · simp
  cases e <;> simp only <;> try simp
  rename_i p sk
  simp only [rustName, bind_ok]
  step with bytes_clone as ⟨c, hc⟩
  step with bytes_clone as ⟨c1, hc1⟩
  step with field_spec as ⟨leak, hleak⟩
  step with push_spec (t := t) _ (by omega) as ⟨v, hv, hl⟩
  step with push_spec (t := ⟨v⟩) _ (by first | omega | (dsimp only at hl ⊢; omega)) as ⟨v1, hv1, hl1⟩
  refine ⟨?_, by first | omega | (dsimp only at hl hl1 ⊢; omega)⟩
  subst hc hc1
  rw [hv1, hv, after_send_any]
  show (⟨_⟩ : ExecTrace) = ⟨_⟩
  congr 2
  show TraceEntryHas.inj (Network.ExecEntryT.mk (absB leak)) = _
  rw [hleak, serialize_key_leak, absB, literalOf_bytes]

theorem compromise_state_spec (t : native.Trace RustString) (k : Usize)
    (cap : t.entries.val.length + 2 ≤ Usize.max) :
    native.Trace.Insts.ExamplesMerkle_authenticationExecutionPBytes.compromise_state rustName t k ⦃ t' =>
      absT t' = runStep ServerState.compromise.reachability k.val (absT t) ∧
      t'.entries.val.length ≤ t.entries.val.length + 2 ⦄ := by
  unfold native.Trace.Insts.ExamplesMerkle_authenticationExecutionPBytes.compromise_state
  rw [runStep_compromise_state]
  simp only [get_val, bind_ok]
  rcases t.entries.val[k.val]? with _ | e
  · simp
  cases e <;> simp only <;> try simp
  rename_i p es
  simp only [rustName, bind_ok]
  step with vec_clone_bytes as ⟨c, hc⟩
  step with fields_spec as ⟨f, hf⟩
  step with field_spec as ⟨leak, hleak⟩
  step with push_spec (t := t) _ (by omega) as ⟨v, hv, hl⟩
  step with push_spec (t := ⟨v⟩) _ (by first | omega | (dsimp only at hl ⊢; omega)) as ⟨v1, hv1, hl1⟩
  refine ⟨?_, by first | omega | (dsimp only at hl hl1 ⊢; omega)⟩
  subst hc
  rw [hv1, hv, after_send_any]
  show (⟨_⟩ : ExecTrace) = ⟨_⟩
  congr 2
  show TraceEntryHas.inj (Network.ExecEntryT.mk (absB leak)) = _
  rw [hleak, hf, serialize_state_leak, absB, literalOf_bytes]
  simp [alloc.vec.Vec.deref]

/-! ## Crypto -/

abbrev NCrypto := native.Trace.Insts.ExamplesMerkle_authenticationRolesCryptoBytes RustString
abbrev NCodec := native.Trace.Insts.ExamplesMerkle_authenticationRolesCodecBytes RustString

theorem view_sign (b : native.Bytes) :
    (absB b).view? Signature.Sign.SubF = match b with
      | .Signature k n m => some { sk := absB k, nonce := absB n, msg := absB m }
      | _ => none := by
  cases b <;> first
    | with_unfolding_all rfl
    | (simp only [absB, Signature.sign, Signature.Sign.SubF.pack, BytesView.view_pack])

theorem absB_eq_iff (a b : native.Bytes) : absB a = absB b ↔ a = b := ⟨absB_inj, fun h => h ▸ rfl⟩

private theorem vk_pack (y : Bytes) : Signature.vk y = ({sk := y} : Signature.Vk.SubF Bytes).pack := rfl

private theorem not_vk (v k : native.Bytes) (h : ∀ x, v ≠ .VerificationKey x) :
    ¬ absB v = ({sk := absB k} : Signature.Vk.SubF Bytes).pack := by
  intro e
  exact h k (absB_inj (show absB v = absB (.VerificationKey k) from e))

theorem verify_absB (vk m sig : native.Bytes) :
    Signature.verify (absB vk) (absB m) (absB sig) = true ↔
      ∃ x k n m', vk = .VerificationKey x ∧ sig = .Signature k n m' ∧ x = k ∧ m' = m := by
  simp only [Signature.verify]
  rw [view_sign]
  cases sig
  case Signature k n m' =>
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hm, hv⟩
      cases vk
      case VerificationKey x =>
        refine ⟨x, k, n, m', rfl, rfl, ?_, absB_inj hm.symm⟩
        have h := absB_inj (show absB (.VerificationKey x) = absB (.VerificationKey k) from hv)
        cases h; rfl
      all_goals exact absurd hv (not_vk _ k (fun _ h => by cases h))
    · rintro ⟨x, k', n', m'', rfl, he, rfl, rfl⟩
      cases he
      exact ⟨rfl, rfl⟩
  all_goals simp

theorem verify_spec (t : native.Trace RustString) (vk m sig : native.Bytes) :
    native.Trace.Insts.ExamplesMerkle_authenticationRolesCryptoBytes.verify t vk m sig ⦃ r =>
      (r = true ↔ Signature.verify (absB vk) (absB m) (absB sig) = true) ⦄ := by
  unfold native.Trace.Insts.ExamplesMerkle_authenticationRolesCryptoBytes.verify
  rw [verify_absB]
  cases vk <;> cases sig <;> simp only <;> try simp
  rename_i x k n m'
  step with bytes_eq as ⟨e, he⟩
  by_cases hx : x = k
  · have : e = true := he.mpr hx
    simp only [this, ↓reduceIte]
    step with bytes_eq as ⟨e2, he2⟩
    simp [he2, hx]
  · have : e = false := by simpa [hx] using he
    simp only [this, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, false_iff, not_and]
    intro hk; exact absurd hk.symm hx

theorem sign_spec (t : native.Trace RustString) (k n m : native.Bytes) :
    native.Trace.Insts.ExamplesMerkle_authenticationRolesCryptoBytes.sign t k n m ⦃ r =>
      absB r = Signature.sign (absB k) (absB n) (absB m) ⦄ := by
  unfold native.Trace.Insts.ExamplesMerkle_authenticationRolesCryptoBytes.sign
  step with bytes_clone as ⟨a, ha⟩
  step with bytes_clone as ⟨b, hb⟩
  step with bytes_clone as ⟨c, hc⟩
  simp [absB, ha, hb, hc]

/-- The dylean tree node of a native node. -/
def treeOf : roles.Node native.Bytes → MerkleTreeNode Bytes Bytes
  | .Empty => .Empty
  | .Leaf x => .Leaf (absB x)
  | .Internal l r => .Internal (absB l) (absB r)

theorem crypto_hash_node_spec (t : native.Trace RustString) (n : roles.Node native.Bytes) :
    native.Trace.Insts.ExamplesMerkle_authenticationRolesCryptoBytes.hash_node t n ⦃ r =>
      absB r = DY.Hash.hash ((MerkleTreeNode.mf (.bytes)).serialize (treeOf n)) ⦄ := by
  unfold native.Trace.Insts.ExamplesMerkle_authenticationRolesCryptoBytes.hash_node
  cases n with
  | Empty =>
    simp only [native.empty, bind_ok]
    step with hash_node_spec as ⟨r, hr⟩
    rw [hr, treeOf, mf_empty, absB_empty]; rfl
  | Leaf x =>
    step with hash_node_spec as ⟨r, hr⟩
    rw [hr, treeOf, mf_leaf]; rfl
  | Internal l r =>
    step with field_spec as ⟨f, hf⟩
    step with hash_node_spec as ⟨h, hh⟩
    rw [hh, hf, treeOf, mf_internal]; rfl

/-! ## History -/

/-- The event or key compromise at position `t` of a dylean trace. -/
def readEvent (tr : ExecTrace) (t : Nat) : Event Participant Bytes :=
  match tr.getEventAt KeyLeak t with
  | some e => .KeyCompromised e.state.participant
  | none => match tr.getEventAt TheEvent t with
    | some (.ServerAuthenticated s e) => .ServerAuthenticated s e
    | some (.ClientAccept s e) => .ClientAccept s e
    | none => .Other

/-- The dylean event of a native event. -/
def evAbs : Event RustString native.Bytes → Event Participant Bytes
  | .Other => .Other
  | .ServerAuthenticated s e => .ServerAuthenticated s.val (absB e)
  | .ClientAccept s e => .ClientAccept s.val (absB e)
  | .KeyCompromised s => .KeyCompromised s.val

theorem event_spec (t : native.Trace RustString) (i : Usize) :
    native.Trace.Insts.ExamplesMerkle_authenticationHistoryPBytes.event rustName t i ⦃ e =>
      evAbs e = readEvent (absT t) i.val ⦄ := by
  unfold native.Trace.Insts.ExamplesMerkle_authenticationHistoryPBytes.event readEvent
  simp only [get_val, bind_ok, Trace.getEventAt, at?_absT]
  rcases t.entries.val[i.val]? with _ | e
  · simp [evAbs]
  cases e <;> simp [proj_keyLeak, proj_event, evAbs, rustName] <;>
    step with bytes_clone as ⟨c, hc⟩ <;> simp [hc, evAbs]

end examples.merkle_authentication
