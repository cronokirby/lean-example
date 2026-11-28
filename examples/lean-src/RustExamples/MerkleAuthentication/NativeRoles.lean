module

public import RustExamples.MerkleAuthentication.NativeTrace
public import Examples.MerkleTree.SecurityTheorems
import all RustExamples.MerkleAuthentication.NativeBytes
import all RustExamples.MerkleAuthentication.NativeCodec
import all RustExamples.MerkleAuthentication.NativeTrace
import all Examples.MerkleTree.Specification
import all DY.Trace.Monad
import all DY.Trace.Manipulation
import all DY.Actions.Network
import all DY.Actions.Random
import all DY.Actions.ProtocolEvent
import all DY.Actions.PersistentGlobalState
import all DY.Actions.PersistentLocalState
import all DY.Actions.LongTermKeys

/-! The Rust roles with the native instance give the traces of the dylean roles.

Each Rust driver, run on a native trace, gives a trace whose image under
`absT` is the trace of the dylean role. The client and prover may instead fail
before they write. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

open DY DY.Example.MerkleTree
open Aeneas Aeneas.Std Result

namespace examples.merkle_authentication

open roles

/-! ## Merkle functions -/

private theorem split_width_loop_eq (n k : Usize) (pos : 0 < k.val) :
    split_width_loop n k ⦃ r => r.val = previousPowerOfTwo.go n.val k.val pos ⦄ := by
  generalize hm : n.val - k.val = m
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    unfold split_width_loop
    rw [previousPowerOfTwo.go]
    by_cases lt : k < n
    · simp only [lt, ↓reduceIte]
      step as ⟨d, hd⟩
      by_cases small : k < d
      · have : k.val * 2 < n.val := by scalar_tac
        simp only [small, ↓reduceIte, this]
        step as ⟨k', hk'⟩
        have pos' : 0 < k'.val := by scalar_tac
        have := ih (n.val - k'.val) (by scalar_tac) k' pos' rfl
        convert this using 3
        congr 1
        scalar_tac
      · have : ¬ k.val * 2 < n.val := by scalar_tac
        simp [small, this]
    · have : ¬ k.val * 2 < n.val := by scalar_tac
      simp [lt, this]

theorem split_width_eq (n : Usize) :
    split_width n ⦃ r => r.val = previousPowerOfTwo n.val ⦄ := by
  unfold split_width previousPowerOfTwo
  exact split_width_loop_eq n 1#usize (by decide)

private theorem previousPowerOfTwo_pos (n : Nat) : 0 < previousPowerOfTwo n := by
  unfold previousPowerOfTwo
  suffices ∀ p h, 0 < previousPowerOfTwo.go n p h from this 1 _
  intro p h
  fun_induction previousPowerOfTwo.go n p h <;> grind

private theorem take_drop_spec {T : Type} (es : Slice T) (k : Usize) (hk : k.val ≤ es.val.length) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := k } es
      = ok (Slice.from (es.val.take k.val) (by scalar_tac)) ∧
    core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := k } es = ok (es.drop k) := by
  constructor <;> simp [core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index, hk, List.slice]

theorem root_native (t : native.Trace RustString) (es : Slice native.Bytes) :
    root NCrypto t es ⦃ r => absB r = merkleTreeHash (.bytes) (es.val.map absB) ⦄ := by
  generalize hn : es.val.length = n
  induction n using Nat.strong_induction_on generalizing es with
  | h n ih =>
    unfold root
    rcases h : es.val with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · have : Slice.len es = 0#usize := by scalar_tac
      simp only [this, ↓reduceIte, bind_ok, List.map_nil]
      step with crypto_hash_node_spec as ⟨r, hr⟩
      rw [hr, merkleTreeHash, merkleTreeHashInput.eq_def]; simp [treeOf]
    · have : Slice.len es = 1#usize := by scalar_tac
      simp only [this, ↓reduceIte, (by decide : (1#usize) ≠ 0#usize), List.map_cons, List.map_nil]
      step as ⟨e0, he0⟩
      step with bytes_clone as ⟨c, hc⟩
      step with crypto_hash_node_spec as ⟨r, hr⟩
      rw [hr, merkleTreeHash, merkleTreeHashInput.eq_def]; simp [treeOf, hc, he0, h]
    · have h0 : Slice.len es ≠ 0#usize := by scalar_tac
      have h1 : Slice.len es ≠ 1#usize := by scalar_tac
      simp only [h0, h1, ↓reduceIte, List.map_cons]
      step with split_width_eq as ⟨k, hk⟩
      have len : (Slice.len es).val = es.val.length := Slice.len_val es
      have two : 2 ≤ es.val.length := by simp [h]
      have klt : k.val < es.val.length := by rw [hk, len]; exact previousPowerOfTwo_le _ two
      have kpos : 0 < k.val := by rw [hk]; exact previousPowerOfTwo_pos _
      obtain ⟨hl, hr⟩ := take_drop_spec es k klt.le
      have rl := ih (es.val.take k.val).length (by simp; omega)
        (Slice.from (es.val.take k.val) (by scalar_tac)) (by simp)
      have rr := ih (es.val.drop k.val).length (by simp; omega) (es.drop k) (by simp [Slice.drop])
      rw [hl]
      step with rl as ⟨left, hleft⟩
      rw [hr]
      step with rr as ⟨right, hright⟩
      step with crypto_hash_node_spec as ⟨r, hr'⟩
      have hk' : previousPowerOfTwo (rest.length + 1 + 1) = k.val := by
        rw [hk, len, h]; simp
      rw [hr']
      conv_rhs => rw [merkleTreeHash, merkleTreeHashInput.eq_def]
      rw [treeOf, hleft, hright]
      simp [Slice.drop, h, List.map_take, List.map_drop, hk']

private theorem mkInclusionProof_congr {l l' : List Bytes} (e : l = l') (i : Nat) (hi : i < l.length) :
    mkInclusionProof (.bytes) l i hi = mkInclusionProof (.bytes) l' i (e ▸ hi) := by
  subst e; rfl

theorem inclusion_path_loop_native (t : native.Trace RustString) (path : alloc.vec.Vec native.Bytes)
    (es : Slice native.Bytes) (i : Usize) (hi : i.val < es.val.length)
    (room : path.val.length + es.val.length ≤ Usize.max) :
    inclusion_path_loop NCrypto t path es i ⦃ r => r.val.map absB =
      path.val.map absB ++ mkInclusionProof (.bytes) (es.val.map absB) i.val (by simpa using hi) ⦄ := by
  suffices H : ∀ n (path : alloc.vec.Vec native.Bytes) (es : Slice native.Bytes) (i : Usize)
      (hi : i.val < es.val.length), path.val.length + es.val.length ≤ Usize.max → es.val.length = n →
      inclusion_path_loop NCrypto t path es i ⦃ r => r.val.map absB =
        path.val.map absB ++ mkInclusionProof (.bytes) (es.val.map absB) i.val (by simpa using hi) ⦄ from
    H _ path es i hi room rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro path es i hi room hn
    unfold inclusion_path_loop
    by_cases one : es.val.length ≤ 1
    · obtain ⟨x, h⟩ : ∃ x, es.val = [x] := by
        match e : es.val, hi with
        | [x], _ => exact ⟨x, rfl⟩
        | x :: y :: r, _ => simp [e] at one
      have : ¬ Slice.len es > 1#usize := by scalar_tac
      simp only [this, ↓reduceIte, WP.spec_ok]
      rw [mkInclusionProof_congr (show es.val.map absB = [absB x] by simp [h]), mkInclusionProof.eq_def]
      simp
    · obtain ⟨x, y, rest, h⟩ : ∃ x y rest, es.val = x :: y :: rest := by
        match e : es.val with
        | [] => simp [e] at hi
        | [x] => simp [e] at one
        | x :: y :: r => exact ⟨x, y, r, rfl⟩
      have : Slice.len es > 1#usize := by scalar_tac
      simp only [this, ↓reduceIte]
      step with split_width_eq as ⟨k, hk⟩
      have len : (Slice.len es).val = es.val.length := Slice.len_val es
      have two : 2 ≤ es.val.length := by simp [h]
      have klt : k.val < es.val.length := by rw [hk, len]; exact previousPowerOfTwo_le _ two
      have kpos : 0 < k.val := by rw [hk]; exact previousPowerOfTwo_pos _
      have hk'' : previousPowerOfTwo (rest.length + 1 + 1) = k.val := by rw [hk, len, h]; simp
      obtain ⟨hl, hr⟩ := take_drop_spec es k klt.le
      have short : path.val.length < Usize.max := by omega
      by_cases lt : i < k
      · have lt' : i.val < k.val := lt
        simp only [lt, ↓reduceIte]
        rw [hr]
        step with root_native as ⟨r0, hr0⟩
        step as ⟨path1, hp1⟩
        rw [hl]
        have hrec := ih (es.val.take k.val).length (by simp; omega) path1
          (Slice.from (es.val.take k.val) (by scalar_tac)) i (by simp; omega)
          (by simp [hp1]; omega) (by simp)
        step with hrec as ⟨r, hr'⟩
        rw [hr', hp1, mkInclusionProof_congr (show es.val.map absB = absB x :: absB y :: rest.map absB by simp [h])]
        conv_rhs => rw [mkInclusionProof.eq_def]
        simp [hr0, Slice.drop, h, hk'', lt', List.map_take, List.map_drop]
      · have lt' : ¬ i.val < k.val := lt
        simp only [lt, ↓reduceIte]
        rw [hl]
        step with root_native as ⟨r0, hr0⟩
        step as ⟨path1, hp1⟩
        rw [hr]
        step as ⟨i', hi'⟩
        have hrec := ih (es.val.drop k.val).length (by simp; omega) path1
          (es.drop k) i' (by simp [Slice.drop]; omega)
          (by simp [hp1, Slice.drop]; omega) (by simp [Slice.drop])
        step with hrec as ⟨r, hr'⟩
        rw [hr', hp1, mkInclusionProof_congr (show es.val.map absB = absB x :: absB y :: rest.map absB by simp [h])]
        conv_rhs => rw [mkInclusionProof.eq_def]
        simp [hr0, Slice.drop, h, hi', hk'', lt', List.map_take, List.map_drop]

theorem path_root_native (t : native.Trace RustString) (path : Slice native.Bytes) (leaf : native.Bytes)
    (i len : Usize) :
    path_root NCrypto t path leaf i len
      ⦃ r => absB r = inclusionProofToRootHash (.bytes) (path.val.map absB) (absB leaf) i.val len.val ⦄ := by
  generalize hn : path.val.length = n
  induction n using Nat.strong_induction_on generalizing path i len with
  | h n ih =>
    unfold path_root
    rcases h : path.val with _ | ⟨first, tail⟩
    · have : Slice.len path = 0#usize := by scalar_tac
      simp only [this, ↓reduceIte, bind_ok]
      step with bytes_clone as ⟨c, hc⟩
      step with crypto_hash_node_spec as ⟨r, hr⟩
      rw [hr, inclusionProofToRootHash, inclusionProofToRootHashInput.eq_def]
      simp [treeOf, hc]
    · have h0 : Slice.len path ≠ 0#usize := by scalar_tac
      simp only [h0, ↓reduceIte]
      step with split_width_eq as ⟨k, hk⟩
      have one : (1#usize).val ≤ path.val.length := by simp [h]
      obtain ⟨-, hr⟩ := take_drop_spec path 1#usize one
      have hrec (i' len' : Usize) := ih tail.length (by simp [← hn, h]) (path.drop 1#usize) i' len'
        (by simp [Slice.drop, h])
      by_cases lt : i < k
      · have lt' : i.val < k.val := lt
        simp only [lt, ↓reduceIte]
        rw [hr]
        step with hrec i k as ⟨inner, hinner⟩
        step as ⟨first', hfirst⟩
        step with bytes_clone as ⟨c, hc⟩
        step with crypto_hash_node_spec as ⟨r, hr'⟩
        have lt'' : i.val < previousPowerOfTwo len.val := by rw [← hk]; exact lt'
        rw [hr', inclusionProofToRootHash]
        conv_rhs => rw [inclusionProofToRootHashInput.eq_def]
        simp [treeOf, hinner, hfirst, hc, h, Slice.drop, lt'', hk, inclusionProofToRootHash]
      · have lt' : ¬ i.val < k.val := lt
        have lt'' : ¬ i.val < previousPowerOfTwo len.val := by rw [← hk]; exact lt'
        simp only [lt, ↓reduceIte]
        have hsub : (if len > k then len - k else ok 0#usize) ⦃ r => r.val = len.val - k.val ⦄ := by
          split
          · step as ⟨r, hr⟩; scalar_tac
          · simp; scalar_tac
        step with hsub as ⟨rest, hrest⟩
        rw [hr]
        step as ⟨i', hi'⟩
        step with hrec i' rest as ⟨inner, hinner⟩
        step as ⟨first', hfirst⟩
        step with bytes_clone as ⟨c, hc⟩
        step with crypto_hash_node_spec as ⟨r, hr'⟩
        rw [hr', inclusionProofToRootHash]
        conv_rhs => rw [inclusionProofToRootHashInput.eq_def]
        simp [treeOf, hinner, hfirst, hc, h, Slice.drop, lt'', hi', hrest, hk, inclusionProofToRootHash]

/-! ## Cores -/

@[simp] theorem ncodec_crypto : NCodec.CryptoInst = NCrypto := rfl
@[simp] theorem ncodec_encode_tbs :
    NCodec.encode_tbs = native.Trace.Insts.ExamplesMerkle_authenticationRolesCodecBytes.encode_tbs := rfl
@[simp] theorem ncodec_encode_signed_root :
    NCodec.encode_signed_root =
      native.Trace.Insts.ExamplesMerkle_authenticationRolesCodecBytes.encode_signed_root := rfl
@[simp] theorem ncodec_encode_opening :
    NCodec.encode_opening = native.Trace.Insts.ExamplesMerkle_authenticationRolesCodecBytes.encode_opening := rfl
@[simp] theorem ncodec_decode_signed_root :
    NCodec.decode_signed_root =
      native.Trace.Insts.ExamplesMerkle_authenticationRolesCodecBytes.decode_signed_root := rfl
@[simp] theorem ncodec_decode_opening :
    NCodec.decode_opening = native.Trace.Insts.ExamplesMerkle_authenticationRolesCodecBytes.decode_opening := rfl
@[simp] theorem ncrypto_sign :
    NCrypto.sign = native.Trace.Insts.ExamplesMerkle_authenticationRolesCryptoBytes.sign := rfl
@[simp] theorem ncrypto_verify :
    NCrypto.verify = native.Trace.Insts.ExamplesMerkle_authenticationRolesCryptoBytes.verify := rfl
@[simp] theorem ncrypto_clone :
    NCrypto.corecloneCloneInst.clone = native.Bytes.Insts.CoreCloneClone.clone := rfl
@[simp] theorem ncrypto_eq :
    NCrypto.corecmpPartialEqInst.eq = native.Bytes.Insts.CoreCmpPartialEqBytes.eq := rfl

abbrev tbs (es : List Bytes) : SignedRootHashTBS := ⟨merkleTreeHash (.bytes) es, es.length⟩

theorem sign_root_native (t : native.Trace RustString) (es : Slice native.Bytes) (sk nonce : native.Bytes) :
    sign_root NCodec t es sk nonce ⦃ w => absB w = DY.Comparse.serialize
      (⟨tbs (es.val.map absB), Signature.sign (absB sk) (absB nonce)
        (DY.Comparse.serialize (tbs (es.val.map absB)))⟩ : SignedRootHash) ⦄ := by
  unfold sign_root
  simp only [ncodec_crypto, ncodec_encode_tbs, ncrypto_sign, ncodec_encode_signed_root]
  step with root_native as ⟨r, hr⟩
  step with encode_tbs_spec as ⟨w, hw⟩
  step with sign_spec as ⟨sig, hsig⟩
  step with encode_signed_root_spec as ⟨out, hout⟩
  rw [hout]
  try simp only at hsig ⊢
  rw [hsig, hw, hr]
  simp [tbs]

theorem open_native (t : native.Trace RustString) (es : Slice native.Bytes) (i : Usize) :
    «open» NCodec t es i ⦃ o => o.map absB =
      if h : i.val < es.val.length then
        some (DY.Comparse.serialize (⟨absB es.val[i.val], i.val,
          mkInclusionProof (.bytes) (es.val.map absB) i.val (by simpa using h)⟩ : ElementAndInclusionProof))
      else none ⦄ := by
  unfold «open»
  by_cases hi : i.val < es.val.length
  · have : ¬ i ≥ Slice.len es := by scalar_tac
    simp only [this, ↓reduceIte, hi, ↓reduceDIte, ncodec_crypto, ncrypto_clone, ncodec_encode_opening]
    step as ⟨x, hx⟩
    step with bytes_clone as ⟨c, hc⟩
    unfold inclusion_path
    step with inclusion_path_loop_native t (alloc.vec.Vec.new native.Bytes) es i hi (by simp) as ⟨v, hv⟩
    step with encode_opening_spec as ⟨w, hw⟩
    simp only [Option.map_some, hw, hc, hx]
    try simp only at hv
    rw [hv]; simp
  · have : i ≥ Slice.len es := by scalar_tac
    simp [this, hi]

/-- The client's checks in dylean terms, with the `usize` bounds of the Rust
decoder. -/
def acceptSpec (vk sr op : Bytes) : Option Bytes :=
  match (DY.Comparse.parse sr : Option SignedRootHash), (DY.Comparse.parse op : Option ElementAndInclusionProof) with
  | some r, some o =>
    if r.tbs.length ≤ Usize.max ∧ o.i ≤ Usize.max ∧ o.inclusionProof.length ≤ Usize.max ∧
      Signature.verify vk (DY.Comparse.serialize r.tbs) r.sig = true ∧
      checkInclusionProof (.bytes) o.inclusionProof o.element o.i r.tbs.rootHash r.tbs.length
    then some o.element else none
  | _, _ => none

theorem accept_native (t : native.Trace RustString) (vk sr op : native.Bytes) :
    accept NCodec t vk sr op ⦃ o => ∀ e, o = some e →
      acceptSpec (absB vk) (absB sr) (absB op) = some (absB e) ⦄ := by
  unfold accept
  simp only [ncodec_crypto, ncodec_decode_signed_root, ncodec_decode_opening, ncodec_encode_tbs,
    ncrypto_verify, ncrypto_eq]
  step with decode_signed_root_spec as ⟨o, ho⟩
  rcases o with _ | ⟨root, len, sig⟩
  · simp
  have hsr := ho _ rfl
  simp only
  step with decode_opening_spec as ⟨o1, ho1⟩
  rcases o1 with _ | ⟨e, i, path⟩
  · simp
  have hop := ho1 _ rfl
  simp only
  step with encode_tbs_spec as ⟨w, hw⟩
  step with verify_spec as ⟨b, hb⟩
  have parse_sr : (DY.Comparse.parse (absB sr) : Option SignedRootHash) =
      some ⟨⟨absB root, len.val⟩, absB sig⟩ := by rw [hsr]; exact DY.Comparse.parse_serialize_inv _
  have parse_op : (DY.Comparse.parse (absB op) : Option ElementAndInclusionProof) =
      some ⟨absB e, i.val, path.val.map absB⟩ := by rw [hop]; exact DY.Comparse.parse_serialize_inv _
  try simp only at hw hb
  rw [hw] at hb
  unfold acceptSpec
  rw [parse_sr, parse_op]
  have bounds : len.val ≤ Usize.max ∧ i.val ≤ Usize.max ∧ (path.val.map absB).length ≤ Usize.max := by
    refine ⟨by scalar_tac, by scalar_tac, by simp⟩
  split
  · rename_i hbt
    step with path_root_native as ⟨c, hc⟩
    step with bytes_eq as ⟨b1, hb1⟩
    split
    · rename_i hb1t
      have hcr := hb1.mp hb1t
      split
      · rename_i hil
        simp only [WP.spec_ok, Option.some.injEq]
        rintro _ rfl
        have hv : Signature.verify (absB vk) (DY.Comparse.serialize (⟨absB root, len.val⟩ : SignedRootHashTBS))
            (absB sig) = true := hb.mp hbt
        have hcheck : checkInclusionProof (.bytes) (path.val.map absB) (absB e) i.val (absB root) len.val := by
          simp only [checkInclusionProof, decide_eq_true_eq]
          refine ⟨?_, by scalar_tac⟩
          rw [← hcr, hc]; simp [alloc.vec.Vec.deref]
        simp [bounds, hv, hcheck]
      · simp
    · simp
  · simp

/-! ## Drivers -/

def ReadOnly {α : Type} (x : Traceful α) : Prop := ∀ tr, after x tr = tr

theorem ReadOnly.bind {α β : Type} {x : Traceful α} {f : α → Traceful β} (hx : ReadOnly x)
    (hf : ∀ a, ReadOnly (f a)) : ReadOnly (x >>= f) := by
  intro tr
  rw [after_bind]
  split <;> simp [hx tr, hf _ _]

theorem readOnly_getEntry {E : Type} [ExecTraceTypes.Has E] (h : Nat) : ReadOnly (getEntry h : Traceful E) :=
  fun _ => rfl

theorem readOnly_receive (h : Nat) : ReadOnly (Network.receiveMessage h) := by
  unfold Network.receiveMessage; exact ReadOnly.bind (readOnly_getEntry h) (fun _ _ => rfl)

theorem readOnly_getGlobalState {S : Type} [ExecTraceTypes.Has (PersistentGlobalState.State.ExecEntryT S)]
    (h : Nat) : ReadOnly (PersistentGlobalState.getGlobalState h : Traceful S) := by
  unfold PersistentGlobalState.getGlobalState; exact ReadOnly.bind (readOnly_getEntry h) (fun _ _ => rfl)

theorem readOnly_getLocalState {S : Type}
    [ExecTraceTypes.Has (PersistentLocalState.State.ExecEntryT S)] (p : Participant) (h : Nat) :
    ReadOnly (PersistentLocalState.getLocalState p h : Traceful S) := by
  unfold PersistentLocalState.getLocalState
  exact ReadOnly.bind (readOnly_getGlobalState h) (fun _ => ReadOnly.bind (after_guard _) (fun _ _ => rfl))

theorem readOnly_getPublicKey (s : Participant) (h : Nat) :
    ReadOnly (LongTermKeys.getPublicKey "MerkleTree PKI" s h) := by
  unfold LongTermKeys.getPublicKey
  exact ReadOnly.bind (readOnly_getGlobalState h) (fun _ => ReadOnly.bind (after_guard _) (fun _ _ => rfl))

theorem readOnly_getPrivateKey (s : Participant) (h : Nat) :
    ReadOnly (LongTermKeys.getPrivateKey "MerkleTree PKI" s h) := by
  unfold LongTermKeys.getPrivateKey; exact ReadOnly.bind (readOnly_getLocalState s h) (fun _ _ => rfl)

@[simp] theorem after_receive (h : Nat) (tr : ExecTrace) :
    after (Network.receiveMessage h) tr = tr := readOnly_receive h tr
@[simp] theorem after_getPublicKey (s : Participant) (h : Nat) (tr : ExecTrace) :
    after (LongTermKeys.getPublicKey "MerkleTree PKI" s h) tr = tr := readOnly_getPublicKey s h tr
@[simp] theorem after_getPrivateKey (s : Participant) (h : Nat) (tr : ExecTrace) :
    after (LongTermKeys.getPrivateKey "MerkleTree PKI" s h) tr = tr := readOnly_getPrivateKey s h tr
@[simp] theorem after_getLocalState (s : Participant) (h : Nat) (tr : ExecTrace) :
    after (PersistentLocalState.getLocalState s h : Traceful ServerState) tr = tr := readOnly_getLocalState s h tr

@[simp] theorem nenv_codec : NEnv.CodecInst = NCodec := rfl

theorem prove_inclusion_native (t : native.Trace RustString) (p : RustString) (h i : Usize)
    (cap : t.entries.val.length + 1 ≤ Usize.max) :
    prove_inclusion NEnv t p h i ⦃ _ t' =>
      (absT t' = absT t ∨ absT t' = after (Server.proveInclusion p.val i.val h.val) (absT t)) ∧
      t'.entries.val.length ≤ t.entries.val.length + 1 ⦄ := by
  unfold prove_inclusion
  step with load_spec as ⟨o, ho⟩
  rcases o with _ | es
  · simp
  simp only [Option.map_some] at ho
  step with open_native as ⟨o1, ho1⟩
  rcases o1 with _ | w
  · simp
  step with send_spec t w (by omega) as ⟨t', ht', hl⟩
  refine ⟨Or.inr ?_, by omega⟩
  rw [ht']
  unfold Server.proveInclusion
  rcases hv : value (PersistentLocalState.getLocalState p.val h.val : Traceful ServerState) (absT t) with _ | st
  · rw [hv] at ho; simp at ho
  rw [hv] at ho
  simp only [Option.map_some, Option.some.injEq] at ho
  rw [after_bind, hv, after_getLocalState]
  obtain ⟨els⟩ := st
  simp only at ho
  subst ho
  by_cases hi : i.val < es.val.length
  · have hi' : i.val < (alloc.vec.Vec.deref es).val.length := by simpa [alloc.vec.Vec.deref] using hi
    simp only [hi', ↓reduceDIte, Option.map_some, Option.some.injEq] at ho1
    have : ¬ (es.val.map absB).length ≤ i.val := by simp; omega
    simp only [List.length_map] at this
    simp only [Network.sendMessage, ho1]
    rw [dif_neg (by simp; omega : ¬ ¬ i.val < (es.val.map absB).length)]
    simp [alloc.vec.Vec.deref]
  · have hi' : ¬ i.val < (alloc.vec.Vec.deref es).val.length := by simpa [alloc.vec.Vec.deref] using hi
    simp [hi'] at ho1

theorem check_inclusion_native (t : native.Trace RustString) (p : RustString) (r op k : Usize)
    (cap : t.entries.val.length + 1 ≤ Usize.max) :
    check_inclusion NEnv t p r op k ⦃ _ t' =>
      (absT t' = absT t ∨ absT t' = after (Client.checkInclusion p.val r.val op.val k.val) (absT t)) ∧
      t'.entries.val.length ≤ t.entries.val.length + 1 ⦄ := by
  unfold check_inclusion
  step with public_key_spec as ⟨o, ho⟩
  rcases o with _ | vk
  · simp
  simp only
  step with receive_spec as ⟨o1, ho1⟩
  rcases o1 with _ | sr
  · simp
  simp only
  step with receive_spec as ⟨o2, ho2⟩
  rcases o2 with _ | opn
  · simp
  simp only
  step with accept_native as ⟨o3, ho3⟩
  rcases o3 with _ | e
  · simp
  have he := ho3 e rfl
  simp only
  step with log_accept_spec t p e (by omega) as ⟨t', ht', hl⟩
  refine ⟨Or.inr ?_, by omega⟩
  rw [ht']
  simp only [Option.map_some] at ho ho1 ho2
  unfold Client.checkInclusion
  simp only [after_bind, value_bind, ← ho, ← ho1, ← ho2, after_getPublicKey, after_receive, value_lift,
    after_lift]
  unfold acceptSpec at he
  split at he
  · rename_i rr oo hp1 hp2
    rw [hp1, hp2]
    split at he
    · rename_i hc
      simp only [Option.some.injEq] at he
      obtain ⟨_, _, _, hv, hck⟩ := hc
      rw [he] at hck
      simp [value_guard, after_guard, hv, hck, he]
    · simp at he
  · simp at he

private def authBody (s : Participant) (h : Nat) (acc : Array Bytes) :
    Traceful (ForInStep (Array Bytes)) := do
  let msg ← Network.receiveMessage h
  ProtocolEvent.logEvent (TheEvent.ServerAuthenticated s msg)
  pure (ForInStep.yield (acc.push msg))

private def authRest (s : Participant) (key : Nat) (elements : Array Bytes) : Traceful (Nat × Nat) := do
  let sk ← LongTermKeys.getPrivateKey "MerkleTree PKI" s key
  let rootHash := merkleTreeHash (.bytes) elements.toList
  let tbs : SignedRootHashTBS := { rootHash, length := elements.size }
  let tbsBytes : Bytes := DY.Comparse.serialize tbs
  let sigNonce ← Random.genRand 32
  let sig := Signature.sign sk sigNonce tbsBytes
  let msg : SignedRootHash := { tbs, sig }
  let msgHandle ← Network.sendMessage (DY.Comparse.serialize msg)
  let stHandle ← PersistentLocalState.storeLocalState s ({ elements := elements.toList } : ServerState)
  return (msgHandle, stHandle)

private theorem authenticate_split (s : Participant) (hs : List Nat) (key : Nat) :
    Server.authenticate s hs key = forIn hs #[] (authBody s) >>= authRest s key := rfl

private theorem value_logEvent (e : TheEvent) (tr : ExecTrace) : value (ProtocolEvent.logEvent e) tr = some () := rfl

private theorem authBody_value (s : Participant) (h : Nat) (acc : Array Bytes) (tr : ExecTrace) :
    value (authBody s h acc) tr = (value (Network.receiveMessage h) tr).map (fun m => .yield (acc.push m)) := by
  unfold authBody
  simp only [value_bind, after_receive]
  rcases value (Network.receiveMessage h) tr with _ | m
  · rfl
  · simp only [value_logEvent, value_pure, Option.map_some]

private theorem authBody_after (s : Participant) (h : Nat) (acc : Array Bytes) (tr : ExecTrace) :
    after (authBody s h acc) tr = match value (Network.receiveMessage h) tr with
      | some m => after (ProtocolEvent.logEvent (TheEvent.ServerAuthenticated s m)) tr
      | none => tr := by
  unfold authBody
  simp only [after_bind, after_receive]
  rcases value (Network.receiveMessage h) tr with _ | m
  · rfl
  · simp only [value_logEvent, after_pure]

@[simp] theorem nenv_private_key :
    NEnv.private_key = native.Trace.Insts.ExamplesMerkle_authenticationRolesEnvPBytes.private_key rustName := rfl

private theorem authenticate_loop_native (t : native.Trace RustString) (s : RustString) (msgs : Slice Usize)
    (key : Usize) (elements : alloc.vec.Vec native.Bytes) (acc : Array Bytes) (i : Usize)
    (hacc : elements.val.map absB = acc.toList) (hlen : elements.val.length = i.val)
    (hi : i.val ≤ msgs.val.length)
    (cap : t.entries.val.length + (msgs.val.length - i.val) + 3 ≤ Usize.max) :
    authenticate_loop NEnv t s msgs key elements i ⦃ _ t' =>
      absT t' = after (forIn ((msgs.val.drop i.val).map UScalar.val) acc (authBody s.val) >>=
        authRest s.val key.val) (absT t) ∧
      t'.entries.val.length ≤ t.entries.val.length + (msgs.val.length - i.val) + 3 ⦄ := by
  generalize hm : msgs.val.length - i.val = m at cap ⊢
  induction m generalizing t elements acc i with
  | zero =>
    have hend : i.val = msgs.val.length := by omega
    unfold authenticate_loop
    have : ¬ i < Slice.len msgs := by scalar_tac
    simp only [this, ↓reduceIte]
    rw [hend, List.drop_length]
    simp only [List.map_nil, List.forIn_nil, pure_bind]
    unfold authRest
    simp only [after_bind, after_getPrivateKey]
    step with private_key_spec as ⟨o, ho⟩
    rcases o with _ | sk
    · rw [← ho]; simp
    simp only [Option.map_some] at ho
    rw [← ho]
    simp only
    step with random_spec t 32#usize (by omega) as ⟨nonce, t1, hn, ht1, hl1⟩
    step with sign_root_native as ⟨w, hw⟩
    step with send_spec t1 w (by omega) as ⟨t2, ht2, hl2⟩
    step with store_spec t2 s elements (by omega) as ⟨t3, ht3, hl3⟩
    refine ⟨?_, by omega⟩
    rw [ht3, ht2, ht1]
    have hd : (alloc.vec.Vec.deref elements).val.map absB = acc.toList := by
      simp only [alloc.vec.Vec.deref]; simpa using hacc
    have hsz : (alloc.vec.Vec.deref elements).val.length = acc.size := by
      have := congrArg List.length hd; simpa using this
    simp only [after_bind, value_bind, value_genRand]
    rw [value_genRand] at hn
    simp only [Option.some.injEq] at hn
    simp only [Network.sendMessage, PersistentLocalState.storeLocalState, PersistentGlobalState.storeGlobalState,
      value_appendEntry, after_appendEntry, after_pure, value_pure]
    have hsz' : acc.size = elements.val.length := by
      have := congrArg List.length hacc; simp at this; omega
    rw [hw, ← hn, hd]
    simp only [tbs, ← hacc, hsz', List.length_map]
    rfl
  | succ m ih =>
    have lt : i.val < msgs.val.length := by omega
    unfold authenticate_loop
    have : i < Slice.len msgs := by scalar_tac
    simp only [this, ↓reduceIte]
    step as ⟨h, hh⟩
    rw [List.drop_eq_getElem_cons lt, List.map_cons, List.forIn_cons, ← hh, bind_assoc, after_bind,
      authBody_value, authBody_after]
    step with receive_spec as ⟨o, ho⟩
    rcases o with _ | msg
    · rw [← ho]; simp; omega
    simp only [Option.map_some] at ho
    rw [← ho]
    simp only [Option.map_some]
    step with log_authenticated_spec t s msg (by omega) as ⟨t1, ht1, hl1⟩
    step as ⟨elements', he⟩
    step as ⟨i', hi'⟩
    have next := ih t1 elements' (acc.push (absB msg)) i' (by simp [he, hacc]) (by simp [he, hlen, hi'])
      (by omega) (by omega) (by omega)
    rw [hi', ht1] at next
    refine WP.spec_mono next ?_
    rintro ⟨_, t'⟩ ⟨h1, h2⟩
    refine ⟨h1, by omega⟩

/-- The server driver gives the trace of `Server.authenticate`. -/
theorem authenticate_native (t : native.Trace RustString) (s : RustString) (msgs : Slice Usize) (key : Usize)
    (cap : t.entries.val.length + msgs.val.length + 3 ≤ Usize.max) :
    authenticate NEnv t s msgs key ⦃ _ t' =>
      absT t' = after (Server.authenticate s.val (msgs.val.map UScalar.val) key.val) (absT t) ∧
      t'.entries.val.length ≤ t.entries.val.length + msgs.val.length + 3 ⦄ := by
  rw [authenticate_split]
  have h := authenticate_loop_native t s msgs key (alloc.vec.Vec.new native.Bytes) #[] 0#usize
    (by simp) (by simp) (by simp) (by simpa using cap)
  simpa using h

end examples.merkle_authentication
