module

public import RustExamples.MerkleAuthentication.NativeBytes
import all RustExamples.MerkleAuthentication.NativeBytes
import all DY.Comparse
import all Comparse.Basic
import all Comparse.Formats.Basic
import all Comparse.Formats.Derived
import all Examples.MerkleTree.Specification

/-! The native codec and Comparse.

Native encoders give exactly the Comparse serialization of the image under
`absB`. Native decoders are sound: when one succeeds, its input is the
encoding of its output, so Comparse parses the image to the image of the output.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

open DY DY.Example.MerkleTree
open Aeneas Aeneas.Std Result

namespace examples.merkle_authentication

/-! ## Words -/

/-- The native literal of the little-endian bytes of a word. -/
def wordB (g : U32) : native.Bytes :=
  .Literal { slice := Array.to_slice (core.num.U32.to_le_bytes g) }

/-- The Comparse piece of a 32-bit word. -/
def wordLit (n : Nat) : Bytes :=
  Literal.literalToBytes (ByteArray.mk (_root_.Comparse.natToLittleEndian 4 n).toArray)

theorem word_spec (g : U32) : native.word g ⦃ b => b = wordB g ⦄ := by
  unfold native.word
  simp only [lift, bind_ok]
  step with alloc.slice.Slice.to_vec_spec core.clone.CloneU8 _ (by intro x _; rfl) as ⟨v, hv⟩
  simp only [wordB]
  congr
  cases v; simp_all

set_option linter.deprecated false in
private theorem le_bytes (g : U32) :
    g.bv.toLEBytes.map (fun b => b.toNat.toUInt8) = _root_.Comparse.natToLittleEndian 4 g.val := by
  have hb : g.bv.toNat = g.val := rfl
  have hlt : g.val < 2^32 := by have := g.hBounds; simpa using this
  rw [BitVec.toLEBytes, if_pos (by decide), BitVec.toLEBytes, if_pos (by decide),
    BitVec.toLEBytes, if_pos (by decide), BitVec.toLEBytes, if_pos (by decide),
    BitVec.toLEBytes, if_neg (by decide)]
  rw [_root_.Comparse.natToLittleEndian, if_neg (by decide), _root_.Comparse.natToLittleEndian,
    if_neg (by decide), _root_.Comparse.natToLittleEndian, if_neg (by decide),
    _root_.Comparse.natToLittleEndian, if_neg (by decide), _root_.Comparse.natToLittleEndian,
    if_pos (by decide)]
  simp only [List.map_cons, List.map_nil, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hb,
    Nat.shiftRight_eq_div_pow, Nat.toUInt8, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1
  all_goals first | trivial | (simp only [Nat.reducePow, Nat.reduceSub]; omega)

theorem absB_wordB (g : U32) : absB (wordB g) = wordLit g.val := by
  have h : (({ slice := Array.to_slice (core.num.U32.to_le_bytes g) } : alloc.vec.Vec U8).val.map
      (fun x => x.val.toUInt8)) = _root_.Comparse.natToLittleEndian 4 g.val := by
    rw [← le_bytes]
    simp only [alloc.vec.Vec.val, Array.to_slice, core.num.U32.to_le_bytes, Slice.from_val,
      Array.from_val, List.map_map]
    rfl
  simp only [absB, literalOf, wordLit, wordB, h]

/-! ## Numbers -/

@[simp] theorem bl_concat (a b : Bytes) : _root_.Comparse.BytesLike.concat a b = Concat.concat a b := rfl

/-- Prepend the words of the groups of `c` with the top bit set, highest outermost. -/
def prepend : native.Count → native.Bytes → native.Bytes
  | .Zero, b => b
  | .More low high, b => prepend high (.Concat (wordB (low ||| 2147483648#u32)) b)

/-- The native encoding of a number followed by `b`. -/
def encNat (c : native.Count) (b : native.Bytes) : native.Bytes :=
  match c with
  | .Zero => .Concat (wordB 0#u32) b
  | .More low high => prepend high (.Concat (wordB low) b)

theorem nat_loop_spec (result : native.Bytes) (rest : native.Count) :
    native.nat_loop result rest ⦃ r => r = prepend rest result ⦄ := by
  induction rest generalizing result with
  | Zero => unfold native.nat_loop; simp [prepend]
  | More low high ih =>
    unfold native.nat_loop
    simp only [lift, bind_ok]
    step with word_spec as ⟨w, hw⟩
    simp only [native.Bytes.pair, bind_ok, hw]
    step with ih as ⟨r, hr⟩
    simp [hr, prepend]

theorem nat_spec (c : native.Count) (s : native.Bytes) :
    native.nat c s ⦃ r => r = encNat c s ⦄ := by
  unfold native.nat
  cases c <;> simp only [native.Count.low, native.Count.high, bind_ok] <;>
    step with word_spec as ⟨w, hw⟩ <;> simp only [native.Bytes.pair, bind_ok, hw] <;>
    step with nat_loop_spec as ⟨r, hr⟩ <;> simp [hr, encNat, prepend]

open _root_.Comparse in
/-- The Comparse words of `m` with the top bit set. -/
def flagged (m : Nat) : List Bytes :=
  (NonExtensibleMessageFormat.unboundedNat.g_aux [] m).map (fun w => wordLit w.val.toNat)

open _root_.Comparse in
private theorem flagged_step (m : Nat) (h : m ≠ 0) :
    flagged m = flagged (m / 2^31) ++ [wordLit (m % 2^31 + 2^31)] := by
  unfold flagged
  rw [NonExtensibleMessageFormat.unboundedNat.g_aux.eq_def, if_neg h,
    NonExtensibleMessageFormat.unboundedNat.g_aux_append]
  have : m % 2^31 + 2^31 < 2^32 := by omega
  simp only [List.map_append, List.map_cons, List.map_nil]
  have e : (UInt32.ofNat (m % 2^31 + 2^31)).toNat = m % 2^31 + 2^31 := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt this
  rw [e]

private theorem concatPrefixes_append (l₁ l₂ : List Bytes) (s : Bytes) :
    _root_.Comparse.concatPrefixes (l₁ ++ l₂) s =
      _root_.Comparse.concatPrefixes l₁ (_root_.Comparse.concatPrefixes l₂ s) := by
  simp [_root_.Comparse.concatPrefixes, List.foldr_append]

private theorem or_flag (low : U32) (h : low.val < 2^31) : (low ||| 2147483648#u32).val = low.val + 2^31 := by
  rw [UScalar.val_or]
  have : (2147483648#u32).val = 2^31 * 1 := by simp
  rw [this, Nat.lor_comm, ← Nat.two_pow_add_eq_or_of_lt h]
  omega

theorem absB_prepend (c : native.Count) (hc : CountWF c) (b : native.Bytes) :
    absB (prepend c b) = _root_.Comparse.concatPrefixes (flagged (countVal c)) (absB b) := by
  induction c generalizing b with
  | Zero => simp [prepend, flagged, countVal, _root_.Comparse.concatPrefixes,
      _root_.Comparse.NonExtensibleMessageFormat.unboundedNat.g_aux]
  | More low high ih =>
    simp only [CountWF] at hc
    obtain ⟨hl, hh, hnz⟩ := hc
    have ne : countVal (.More low high) ≠ 0 := by
      intro z; simp only [countVal] at z
      have : countVal high = 0 := by omega
      exact hnz ((countVal_zero_iff hh).mp this) (by omega)
    rw [prepend, ih hh, flagged_step _ ne, concatPrefixes_append]
    simp only [countVal]
    have h1 : (low.val + 2^31 * countVal high) / 2^31 = countVal high := by omega
    have h2 : (low.val + 2^31 * countVal high) % 2^31 = low.val := by omega
    rw [h1, h2]
    simp [_root_.Comparse.concatPrefixes, absB, absB_wordB, or_flag low hl]

open _root_.Comparse in
theorem unboundedNat_serialize (n : Nat) :
    (NonExtensibleMessageFormat.unboundedNat (Bytes := Bytes)).serialize n =
      flagged (n / 2^31) ++ [wordLit (n % 2^31)] := by
  have fold : ∀ (l : List {x : UInt32 // ¬ (UInt32.toNat x < 2^31)}) (t : List Bytes),
      ((l.map Subtype.val).map (NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize).foldr
        (· ++ ·) t = l.map (fun w => wordLit w.val.toNat) ++ t := by
    intro l t; induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.foldr_cons, ih]; rfl
  have lt : n % 2^31 < 2^32 := by omega
  show NonExtensibleMessageFormat.listUntil.serialize _ _ _ = _
  simp only [NonExtensibleMessageFormat.listUntil.serialize, NonExtensibleMessageFormat.subtype.g,
    NonExtensibleMessageFormat.unboundedNat.g, fold, flagged]
  congr 2
  have e : (UInt32.ofNat (n % 2^31)).toNat = n % 2^31 := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt lt
  show [wordLit (UInt32.ofNat (n % 2^31)).toNat] = _
  rw [e]

theorem absB_encNat (c : native.Count) (hc : CountWF c) (b : native.Bytes) :
    absB (encNat c b) = _root_.Comparse.concatPrefixes
      ((_root_.Comparse.NonExtensibleMessageFormat.unboundedNat (Bytes := Bytes)).serialize (countVal c))
      (absB b) := by
  rw [unboundedNat_serialize, concatPrefixes_append]
  cases c with
  | Zero =>
    simp [encNat, countVal, flagged, absB, absB_wordB, _root_.Comparse.concatPrefixes,
      _root_.Comparse.NonExtensibleMessageFormat.unboundedNat.g_aux]
  | More low high =>
    simp only [CountWF] at hc
    simp only [encNat, absB_prepend high hc.2.1, countVal]
    have h1 : (low.val + 2^31 * countVal high) / 2^31 = countVal high := by omega
    have h2 : (low.val + 2^31 * countVal high) % 2^31 = low.val := by omega
    rw [h1, h2]
    simp [_root_.Comparse.concatPrefixes, absB, absB_wordB]

/-! ## Fields, lists and tree nodes -/

open _root_.Comparse in
/-- A Comparse field: the length, the bytes, then `s`. -/
def fieldT (b s : Bytes) : Bytes :=
  concatPrefixes ((NonExtensibleMessageFormat.unboundedBytes (Bytes := Bytes)).serialize b) s

def emptyB : Bytes := Literal.literalToBytes .empty

open _root_.Comparse in
theorem unboundedBytes_serialize (b : Bytes) :
    (NonExtensibleMessageFormat.unboundedBytes (Bytes := Bytes)).serialize b =
      (NonExtensibleMessageFormat.unboundedNat (Bytes := Bytes)).serialize (Bytes.length b) ++ [b] := by
  rfl

theorem absB_empty : absB (.Literal (alloc.vec.Vec.new U8)) = emptyB := rfl

theorem mf_leaf (x : Bytes) : (MerkleTreeNode.mf (.bytes)).serialize (MerkleTreeNode.Leaf x : MerkleTreeNode Bytes Bytes) =
    Concat.concat (Literal.literalToBytes (ByteArray.mk #[1])) x := by
  with_unfolding_all rfl

theorem mf_empty : (MerkleTreeNode.mf (.bytes)).serialize (MerkleTreeNode.Empty : MerkleTreeNode Bytes Bytes) =
    Concat.concat (Literal.literalToBytes (ByteArray.mk #[0])) emptyB := by
  with_unfolding_all rfl

theorem mf_internal (l r : Bytes) : (MerkleTreeNode.mf (.bytes)).serialize (MerkleTreeNode.Internal l r : MerkleTreeNode Bytes Bytes) =
    Concat.concat (Literal.literalToBytes (ByteArray.mk #[2])) (fieldT l r) := by
  with_unfolding_all rfl

theorem field_spec (b s : native.Bytes) : native.field b s ⦃ r => absB r = fieldT (absB b) (absB s) ⦄ := by
  unfold native.field
  step with length_spec as ⟨len, hw, hv⟩
  simp only [native.Bytes.pair, bind_ok]
  step with nat_spec as ⟨r, hr⟩
  rw [hr, absB_encNat _ hw, fieldT, unboundedBytes_serialize, concatPrefixes_append, hv]
  rfl

open _root_.Comparse in
/-- The Comparse list of fields. -/
def listT (l : List Bytes) : Bytes :=
  ExtensibleMessageFormat.list.serialize (NonExtensibleMessageFormat.unboundedBytes (Bytes := Bytes)) l

private theorem listT_cons (h : Bytes) (t : List Bytes) : listT (h :: t) = fieldT h (listT t) := rfl
private theorem listT_nil : listT [] = emptyB := rfl

private theorem fields_loop_spec (es : Slice native.Bytes) (result : native.Bytes) (i : Usize)
    (hi : i.val ≤ es.val.length) :
    native.fields_loop es result i ⦃ r => absB r =
      (es.val.take i.val).foldr (fun h acc => fieldT (absB h) acc) (absB result) ⦄ := by
  generalize hn : i.val = n
  induction n generalizing i result with
  | zero =>
    unfold native.fields_loop
    have : ¬ i > 0#usize := by scalar_tac
    simp [this]
  | succ n ih =>
    unfold native.fields_loop
    have : i > 0#usize := by scalar_tac
    simp only [this, ↓reduceIte]
    step as ⟨j, hj⟩
    step as ⟨x, hx⟩
    step with bytes_clone as ⟨y, hy⟩
    step with field_spec as ⟨r, hr⟩
    step with ih r j (by scalar_tac) (by scalar_tac) as ⟨r', hr'⟩
    rw [hr', hr, hy, hx]
    have hj' : j.val = n := by scalar_tac
    rw [show n + 1 = j.val + 1 by omega, List.take_succ_eq_append_getElem (by omega), List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil, hj']

theorem fields_spec (es : Slice native.Bytes) :
    native.fields es ⦃ r => absB r = listT (es.val.map absB) ⦄ := by
  unfold native.fields
  simp only [native.empty, bind_ok]
  step with fields_loop_spec es _ (Slice.len es) (by simp) as ⟨r, hr⟩
  rw [hr, absB_empty]
  simp only [Slice.len_val, List.take_length]
  induction es.val with
  | nil => rfl
  | cons h t ih => simp [listT_cons, ih]

theorem hash_node_spec (tag : U8) (c : native.Bytes) :
    native.hash_node tag c ⦃ r =>
      absB r = DY.Hash.hash (Concat.concat (literalOf (alloc.vec.Vec.from [tag] (by scalar_tac))) (absB c)) ⦄ := by
  unfold native.hash_node
  step as ⟨v, hv⟩
  simp only [native.Bytes.pair, bind_ok, WP.spec_ok, absB]
  congr 3
  apply alloc.vec.Vec.ext; simpa [alloc.vec.Vec.from_val] using hv

/-! ## Messages -/

open _root_.Comparse in
/-- The Comparse encoding of a number followed by `s`. -/
def natT (n : Nat) (s : Bytes) : Bytes :=
  concatPrefixes ((NonExtensibleMessageFormat.unboundedNat (Bytes := Bytes)).serialize n) s

theorem serialize_tbs (r : Bytes) (n : Nat) :
    DY.Comparse.serialize (⟨r, n⟩ : SignedRootHashTBS) = fieldT r (natT n emptyB) := by
  open _root_.Comparse in
  rw [show DY.Comparse.serialize (⟨r, n⟩ : SignedRootHashTBS) =
      concatPrefixes ((NonExtensibleMessageFormat.unboundedBytes (Bytes := Bytes)).serialize r ++
        (NonExtensibleMessageFormat.unboundedNat (Bytes := Bytes)).serialize n) emptyB from by
      with_unfolding_all rfl, concatPrefixes_append]
  rfl

theorem serialize_signed_root (r : Bytes) (n : Nat) (sig : Bytes) :
    DY.Comparse.serialize (⟨⟨r, n⟩, sig⟩ : SignedRootHash) = fieldT r (natT n (fieldT sig emptyB)) := by
  open _root_.Comparse in
  rw [show DY.Comparse.serialize (⟨⟨r, n⟩, sig⟩ : SignedRootHash) =
      concatPrefixes (((NonExtensibleMessageFormat.unboundedBytes (Bytes := Bytes)).serialize r ++
        (NonExtensibleMessageFormat.unboundedNat (Bytes := Bytes)).serialize n) ++
        (NonExtensibleMessageFormat.unboundedBytes (Bytes := Bytes)).serialize sig) emptyB from by
      with_unfolding_all rfl, concatPrefixes_append, concatPrefixes_append]
  rfl

theorem serialize_opening (e : Bytes) (i : Nat) (path : List Bytes) :
    DY.Comparse.serialize (⟨e, i, path⟩ : ElementAndInclusionProof) = fieldT e (natT i (listT path)) := by
  with_unfolding_all rfl

theorem encNat_spec (n : Usize) :
    native.Count.from_usize n ⦃ c => CountWF c ∧ ∀ s, absB (encNat c s) = natT n.val (absB s) ⦄ := by
  step with from_usize_spec as ⟨c, hw, hv⟩
  exact ⟨hw, fun s => by rw [absB_encNat _ hw, ← hv]; rfl⟩

open native.Trace.Insts in
theorem encode_tbs_spec {P : Type} (t : native.Trace P) (r : native.Bytes) (len : Usize) :
    ExamplesMerkle_authenticationRolesCodecBytes.encode_tbs t r len ⦃ w =>
      absB w = DY.Comparse.serialize (⟨absB r, len.val⟩ : SignedRootHashTBS) ⦄ := by
  unfold ExamplesMerkle_authenticationRolesCodecBytes.encode_tbs
  step with bytes_clone as ⟨b, hb⟩
  step with encNat_spec as ⟨c, hcw, hce⟩
  simp only [native.empty, bind_ok]
  step with nat_spec as ⟨b2, hb2⟩
  step with field_spec as ⟨w, hw⟩
  rw [hw, hb2, hce, absB_empty, hb, serialize_tbs]

open native.Trace.Insts in
theorem encode_signed_root_spec {P : Type} (t : native.Trace P) (sr : roles.SignedRoot native.Bytes) :
    ExamplesMerkle_authenticationRolesCodecBytes.encode_signed_root t sr ⦃ w =>
      absB w = DY.Comparse.serialize (⟨⟨absB sr.root, sr.length.val⟩, absB sr.signature⟩ : SignedRootHash) ⦄ := by
  unfold ExamplesMerkle_authenticationRolesCodecBytes.encode_signed_root
  step with bytes_clone as ⟨b, hb⟩
  step with encNat_spec as ⟨c, hcw, hce⟩
  step with bytes_clone as ⟨b1, hb1⟩
  simp only [native.empty, bind_ok]
  step with field_spec as ⟨b3, hb3⟩
  step with nat_spec as ⟨b4, hb4⟩
  step with field_spec as ⟨w, hw⟩
  rw [hw, hb4, hce, hb3, absB_empty, hb, hb1, serialize_signed_root]

open native.Trace.Insts in
theorem encode_opening_spec {P : Type} (t : native.Trace P) (o : roles.Opening native.Bytes) :
    ExamplesMerkle_authenticationRolesCodecBytes.encode_opening t o ⦃ w =>
      absB w = DY.Comparse.serialize
        (⟨absB o.element, o.index.val, o.path.val.map absB⟩ : ElementAndInclusionProof) ⦄ := by
  unfold ExamplesMerkle_authenticationRolesCodecBytes.encode_opening
  step with bytes_clone as ⟨b, hb⟩
  step with encNat_spec as ⟨c, hcw, hce⟩
  step with fields_spec as ⟨b1, hb1⟩
  step with nat_spec as ⟨b2, hb2⟩
  step with field_spec as ⟨w, hw⟩
  rw [hw, hb2, hce, hb1, hb, serialize_opening]
  simp [alloc.vec.Vec.deref]

/-! ## Decoding -/

private theorem fromLE_toNat (l : List U8) :
    (BitVec.fromLEBytes (l.map U8.bv)).toNat =
      _root_.Comparse.littleEndianToNat (l.map (fun x => x.val.toUInt8)) := by
  induction l with
  | nil => rw [List.map_nil, BitVec.fromLEBytes]; simp [_root_.Comparse.littleEndianToNat]
  | cons x xs ih =>
    rw [List.map_cons, BitVec.fromLEBytes]
    simp only [List.map_cons, _root_.Comparse.littleEndianToNat, List.length_cons, List.length_map]
    have hx : x.bv.toNat < 2^8 := by have := x.hBounds; simpa using this
    have hr := BitVec.isLt (BitVec.fromLEBytes (xs.map U8.bv))
    simp only [List.length_map] at hr
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth, ih] at *
    have hu : (x.val.toUInt8).toNat = x.val := by
      simp [Nat.toUInt8, UInt8.toNat_ofNat]
    rw [hu]
    have hxv : x.bv.toNat = x.val := rfl
    rw [hxv] at hx ⊢
    generalize _root_.Comparse.littleEndianToNat (xs.map (fun x => x.val.toUInt8)) = L at hr ⊢
    simp only [List.length_map] at hr ⊢
    generalize xs.length = n at hr ⊢
    have hW : 2^(8*(n+1)) = 2^(8*n) * 2^8 := by rw [Nat.mul_add, Nat.pow_add]
    have hpos : 0 < 2^(8*n) := Nat.two_pow_pos _
    have hx' : x.val < 2^(8*(n+1)) := by rw [hW]; have : 1 ≤ 2^(8*n) := hpos; nlinarith
    have hL' : L < 2^(8*(n+1)) := by rw [hW]; nlinarith
    have hS : L <<< 8 < 2^(8*(n+1)) := by rw [Nat.shiftLeft_eq, hW]; exact Nat.mul_lt_mul_of_pos_right hr (by decide)
    rw [Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hL', Nat.mod_eq_of_lt hS, Nat.lor_comm,
      ← Nat.shiftLeft_add_eq_or_of_lt hx L, Nat.shiftLeft_eq]
    omega

private theorem from_le_val (a : Array U8 4#usize) :
    (core.num.U32.from_le_bytes a).val =
      _root_.Comparse.littleEndianToNat (a.val.map (fun x => x.val.toUInt8)) := by
  rw [← fromLE_toNat a.val]; rfl

theorem word_read (word : alloc.vec.Vec U8) (h : word.val.length = 4) (h0 : 0 < word.val.length)
    (h1 : 1 < word.val.length) (h2 : 2 < word.val.length) (h3 : 3 < word.val.length) :
    wordLit (core.num.U32.from_le_bytes (Array.make 4#usize [word.val[0], word.val[1], word.val[2], word.val[3]]
      (by simp))).val = literalOf word := by
  have hl : word.val = [word.val[0], word.val[1], word.val[2], word.val[3]] := by
    apply List.ext_getElem (by simp [h]); intro i hi _
    have : i < 4 := by omega
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  have hv : (core.num.U32.from_le_bytes (Array.make 4#usize [word.val[0], word.val[1], word.val[2], word.val[3]]
      (by simp))).val = _root_.Comparse.littleEndianToNat (word.val.map (fun x => x.val.toUInt8)) := by
    rw [from_le_val]
    simp only [Array.make, Array.from_val]
    rw [← hl]
  rw [hv, wordLit, literalOf]
  congr 2
  have := _root_.Comparse.natToLittleEndian_littleEndianToNat (word.val.map (fun x => x.val.toUInt8))
  simp only [List.length_map, h] at this
  rw [this]

deriving instance DecidableEq for native.Count

theorem group_eq (low : U32) (high : native.Count) :
    native.Count.group low high =
      ok (if low.val = 0 ∧ high = .Zero then .Zero else .More low high) := by
  unfold native.Count.group
  by_cases h : low = 0#u32
  · subst h; cases high <;> simp
  · have : low.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by simpa using e))
    simp [h, this]

theorem absB_prepend_congr (v : native.Count) {b b' : native.Bytes} (h : absB b = absB b') :
    absB (prepend v b) = absB (prepend v b') := by
  induction v generalizing b b' with
  | Zero => exact h
  | More low high ih => exact ih (by simp [absB, h])

theorem read_nat_loop_spec (input : native.Bytes) (value : native.Count) (hv : CountWF value) :
    native.read_nat_loop input value ⦃ o => ∀ c rest, o = some (c, rest) →
      CountWF c ∧ absB (encNat c rest) = absB (prepend value input) ⦄ := by
  induction input generalizing value with
  | Concat first rest _ ih =>
    unfold native.read_nat_loop
    simp only [native.Bytes.parts, bind_ok]
    cases first with
    | Literal word =>
      by_cases h4 : word.val.length = 4
      swap
      · simp [h4]
      simp only [uncurry_apply_pair]
      have hne : (alloc.vec.Vec.len word != 4#usize) = false := by
        simp only [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq; simp [h4]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      simp only [lift, bind_ok]
      have hwl : wordLit (core.num.U32.from_le_bytes (Array.make 4#usize [i1, i2, i3, i4]
          (by simp))).val = literalOf word := by
        subst hi1 hi2 hi3 hi4; exact word_read word h4 (by omega) (by omega) (by omega) (by omega)
      generalize core.num.U32.from_le_bytes (Array.make 4#usize [i1, i2, i3, i4] _) = group at hwl ⊢
      have gb : group.val < 2^32 := by have := group.hBounds; simpa using this
      have hm := mask31 group
      -- the result in the final case
      have fin : ∀ (hne : ¬ ((group &&& 2147483647#u32).val = 0 ∧ value = .Zero)), group.val < 2^31 →
          CountWF (.More (group &&& 2147483647#u32) value) ∧
          absB (encNat (.More (group &&& 2147483647#u32) value) rest) =
            absB (prepend value ((native.Bytes.Literal word).Concat rest)) := by
        intro hne glt
        refine ⟨⟨by omega, hv, fun z => fun e => hne ⟨e, z⟩⟩, ?_⟩
        simp only [encNat]
        apply absB_prepend_congr
        simp only [absB, absB_wordB, hm, Nat.mod_eq_of_lt glt, ← hwl]
      have finz : ∀ (z : (group &&& 2147483647#u32).val = 0 ∧ value = .Zero), group.val < 2^31 →
          absB (encNat .Zero rest) = absB (prepend value ((native.Bytes.Literal word).Concat rest)) := by
        intro z glt
        obtain ⟨z1, rfl⟩ := z
        rw [hm, Nat.mod_eq_of_lt glt] at z1
        simp only [encNat, prepend, absB, absB_wordB, ← hwl, z1]; rfl
      have step_rec : ∀ (hne : ¬ ((group &&& 2147483647#u32).val = 0 ∧ value = .Zero)), 2^31 ≤ group.val →
          absB (prepend (.More (group &&& 2147483647#u32) value) rest) =
            absB (prepend value ((native.Bytes.Literal word).Concat rest)) := by
        intro hne ge
        simp only [prepend]
        apply absB_prepend_congr
        simp only [absB, absB_wordB, or_flag _ (by rw [hm]; omega), hm, ← hwl]
        congr 3; omega
      have tail : ∀ (ok0 : value = .Zero → group.val ≠ 2^31),
          (do
            let value1 ← native.Count.group (group &&& 2147483647#u32) value
            if group < 2147483648#u32 then ok (some (value1, rest)) else native.read_nat_loop rest value1)
          ⦃ o => ∀ (c : native.Count) (rest_1 : native.Bytes), o = some (c, rest_1) →
            CountWF c ∧ absB (encNat c rest_1) = absB (prepend value ((native.Bytes.Literal word).Concat rest)) ⦄ := by
        intro ok0
        simp only [bind_ok, group_eq]
        by_cases glt : group.val < 2^31
        · have : group < 2147483648#u32 := by scalar_tac
          simp only [this, ↓reduceIte, WP.spec_ok]
          intro c r h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          split
          · rename_i z; exact ⟨trivial, finz z glt⟩
          · rename_i z; exact fin z glt
        · have : ¬ group < 2147483648#u32 := by scalar_tac
          have hne : ¬ ((group &&& 2147483647#u32).val = 0 ∧ value = .Zero) := by
            rintro ⟨z1, rfl⟩; rw [hm] at z1; exact ok0 rfl (by omega)
          simp only [this, ↓reduceIte, hne]
          have wf : CountWF (.More (group &&& 2147483647#u32) value) :=
            ⟨by omega, hv, fun z e => hne ⟨e, z⟩⟩
          apply WP.spec_mono (ih _ wf)
          intro o ho c r h
          obtain ⟨hcw, heq⟩ := ho c r h
          exact ⟨hcw, heq.trans (step_rec hne (by omega))⟩
      cases value with
      | Zero =>
        simp only [bind_ok, ↓reduceIte]
        by_cases g2 : group = 2147483648#u32
        · simp [g2]
        · simp only [g2, ↓reduceIte]
          exact tail (fun _ e => g2 (UScalar.eq_of_val_eq (by simpa using e)))
      | More a b =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        exact tail (fun e => by cases e)
    | _ => simp
  | _ => unfold native.read_nat_loop; simp [native.Bytes.parts]

theorem read_nat_spec (w : native.Bytes) :
    native.read_nat w ⦃ o => ∀ c rest, o = some (c, rest) →
      CountWF c ∧ absB w = natT (countVal c) (absB rest) ⦄ := by
  unfold native.read_nat
  apply WP.spec_mono (read_nat_loop_spec w .Zero trivial)
  intro o h c rest e
  obtain ⟨hw, he⟩ := h c rest e
  refine ⟨hw, ?_⟩
  have := absB_encNat c hw rest
  rw [he] at this
  exact this

theorem read_usize_spec (w : native.Bytes) :
    native.read_usize w ⦃ o => ∀ n rest, o = some (n, rest) → absB w = natT n.val (absB rest) ⦄ := by
  unfold native.read_usize
  step with read_nat_spec as ⟨o, ho⟩
  rcases o with _ | ⟨c, rest⟩
  · simp
  obtain ⟨hw, he⟩ := ho c rest rfl
  simp only
  step with to_usize_spec c hw as ⟨o1, ho1⟩
  rcases o1 with _ | n
  · simp
  simp only [WP.spec_ok, Option.some.injEq, Prod.mk.injEq, and_imp]
  rintro _ _ rfl rfl
  simp only at ho1
  rw [he, ho1]

theorem read_field_spec (w : native.Bytes) :
    native.read_field w ⦃ o => ∀ v s, o = some (v, s) → absB w = fieldT (absB v) (absB s) ⦄ := by
  unfold native.read_field
  step with read_nat_spec as ⟨o, ho⟩
  rcases o with _ | ⟨len, rest⟩
  · simp
  obtain ⟨hw, he⟩ := ho len rest rfl
  simp only
  cases rest
  case Concat value suffix =>
    simp only [native.Bytes.parts, bind_ok, uncurry_apply_pair]
    step with length_spec as ⟨c, hcw, hcv⟩
    step with count_eq as ⟨b, hb⟩
    split
    · rename_i hbt
      have := hb.mp hbt; subst this
      simp only [WP.spec_ok, Option.some.injEq, Prod.mk.injEq, and_imp]
      rintro _ _ rfl rfl
      rw [he, hcv, fieldT, unboundedBytes_serialize, concatPrefixes_append]
      rfl
    · simp
  all_goals simp [native.Bytes.parts]

private theorem length_concatPrefixes (l : List Bytes) (s : Bytes) :
    Bytes.length s ≤ Bytes.length (_root_.Comparse.concatPrefixes l s) := by
  induction l with
  | nil => simp [_root_.Comparse.concatPrefixes]
  | cons h t ih =>
    simp only [_root_.Comparse.concatPrefixes, List.foldr_cons, bl_concat, Concat.length_concat] at ih ⊢
    omega

private theorem length_wordLit (n : Nat) : Bytes.length (wordLit n) = 4 := by
  simp [wordLit, Literal.length_literalToBytes, ByteArray.size, _root_.Comparse.length_natToLittleEndian]

theorem length_fieldT (b s : Bytes) : Bytes.length s < Bytes.length (fieldT b s) := by
  rw [fieldT, unboundedBytes_serialize, concatPrefixes_append, unboundedNat_serialize, concatPrefixes_append]
  refine Nat.lt_of_lt_of_le ?_ (length_concatPrefixes _ _)
  simp [_root_.Comparse.concatPrefixes, Concat.length_concat, length_wordLit]
  omega

private theorem read_fields_loop_spec (input : native.Bytes) (result : alloc.vec.Vec native.Bytes) :
    native.read_fields_loop input result ⦃ o => ∀ vs, o = some vs →
      ∃ tail : List native.Bytes, vs.val = result.val ++ tail ∧ absB input = listT (tail.map absB) ⦄ := by
  generalize hn : Bytes.length (absB input) = n
  induction n using Nat.strong_induction_on generalizing input result with
  | h n ih =>
    unfold native.read_fields_loop
    simp only [native.empty, bind_ok]
    step with bytes_eq as ⟨e, he⟩
    split
    · rename_i het
      have := he.mp het; subst this
      simp only [WP.spec_ok, Option.some.injEq]
      rintro vs rfl
      exact ⟨[], by simp, by rw [absB_empty]; rfl⟩
    · step with read_field_spec as ⟨o, ho⟩
      rcases o with _ | ⟨value, rest⟩
      · simp
      have hw := ho value rest rfl
      simp only [uncurry_apply_pair]
      split
      · simp
      · step with bytes_clone as ⟨c, hc⟩
        step as ⟨r1, hr1⟩
        have lt : Bytes.length (absB rest) < n := by rw [← hn, hw]; exact length_fieldT _ _
        apply WP.spec_mono (ih _ lt rest r1 rfl)
        intro o h vs e
        obtain ⟨tail, ht, ha⟩ := h vs e
        refine ⟨value :: tail, by rw [ht, hr1, hc]; simp, ?_⟩
        rw [hw, ha]; rfl

theorem read_fields_spec (input : native.Bytes) :
    native.read_fields input ⦃ o => ∀ vs, o = some vs → absB input = listT (vs.val.map absB) ⦄ := by
  unfold native.read_fields
  apply WP.spec_mono (read_fields_loop_spec input _)
  intro o h vs e
  obtain ⟨tail, ht, ha⟩ := h vs e
  rw [ha, ht]; simp

open native.Trace.Insts in
theorem decode_signed_root_spec {P : Type} (t : native.Trace P) (w : native.Bytes) :
    ExamplesMerkle_authenticationRolesCodecBytes.decode_signed_root t w ⦃ o => ∀ sr, o = some sr →
      absB w = DY.Comparse.serialize
        (⟨⟨absB sr.root, sr.length.val⟩, absB sr.signature⟩ : SignedRootHash) ⦄ := by
  unfold ExamplesMerkle_authenticationRolesCodecBytes.decode_signed_root
  step with read_field_spec as ⟨o, ho⟩
  rcases o with _ | ⟨root, rest⟩
  · simp
  have h1 := ho root rest rfl
  simp only [uncurry_apply_pair]
  step with read_usize_spec as ⟨o1, ho1⟩
  rcases o1 with _ | ⟨len, rest1⟩
  · simp
  have h2 := ho1 len rest1 rfl
  simp only [uncurry_apply_pair]
  step with read_field_spec as ⟨o2, ho2⟩
  rcases o2 with _ | ⟨sig, fin⟩
  · simp
  have h3 := ho2 sig fin rfl
  simp only [uncurry_apply_pair, native.empty, bind_ok]
  step with bytes_eq as ⟨e, he⟩
  split
  · rename_i het
    have := he.mp het; subst this
    step with bytes_clone as ⟨r', hr'⟩
    step with bytes_clone as ⟨s', hs'⟩
    simp only [WP.spec_ok, Option.some.injEq]
    rintro sr rfl
    simp only [hr', hs']
    rw [h1, h2, h3, absB_empty, serialize_signed_root]
  · simp

open native.Trace.Insts in
theorem decode_opening_spec {P : Type} (t : native.Trace P) (w : native.Bytes) :
    ExamplesMerkle_authenticationRolesCodecBytes.decode_opening t w ⦃ o => ∀ op, o = some op →
      absB w = DY.Comparse.serialize
        (⟨absB op.element, op.index.val, op.path.val.map absB⟩ : ElementAndInclusionProof) ⦄ := by
  unfold ExamplesMerkle_authenticationRolesCodecBytes.decode_opening
  step with read_field_spec as ⟨o, ho⟩
  rcases o with _ | ⟨element, rest⟩
  · simp
  have h1 := ho element rest rfl
  simp only [uncurry_apply_pair]
  step with read_usize_spec as ⟨o1, ho1⟩
  rcases o1 with _ | ⟨index, path⟩
  · simp
  have h2 := ho1 index path rfl
  simp only [uncurry_apply_pair]
  step with read_fields_spec as ⟨o2, ho2⟩
  rcases o2 with _ | path1
  · simp
  have h3 := ho2 path1 rfl
  simp only
  step with bytes_clone as ⟨e', he'⟩
  simp only [WP.spec_ok, Option.some.injEq]
  rintro op rfl
  simp only [he']
  rw [h1, h2, h3, serialize_opening]

end examples.merkle_authentication
