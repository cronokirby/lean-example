module

public import RustExamples.Gen.Funs
public import Examples.MerkleTree.Instance
public import Examples.MerkleTree.SecurityTheorems
import all Examples.MerkleTree.Specification
import all DY.Trace.Monad
import all DY.Actions.Network
import all DY.Actions.ProtocolEvent
import all DY.Actions.PersistentGlobalState
import all DY.Actions.PersistentLocalState
import all DY.Actions.LongTermKeys
import all DY.Bytes.Basic
import all DY.ALaCarte.Basic
import all DY.EquationalTheory.Literal
import all DY.EquationalTheory.Concat
import all DY.EquationalTheory.Hash
import all DY.EquationalTheory.Sign
import all DY.Actions.Random
import all Examples.MerkleTree.Instance

/-! The native term algebra of `native.rs` and dylean's symbolic bytes.

`absB` maps each native term to the dylean term with the same constructors.
It is injective, and the generated `clone` and `==` of native terms are the
identity and decidable equality. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

open DY DY.Example.MerkleTree
open Aeneas Aeneas.Std Result

namespace examples.merkle_authentication

/-- The dylean literal of a native byte vector. -/
public def literalOf (v : alloc.vec.Vec U8) : Bytes :=
  Literal.literalToBytes (ByteArray.mk ((v.val.map (fun x => x.val.toUInt8)).toArray))

/-- The dylean term with the same constructors. -/
public def absB : native.Bytes → Bytes
  | .Literal v => literalOf v
  | .Concat a b => Concat.concat (absB a) (absB b)
  | .Random t l => Random.makeRand t.val l.val
  | .Hash x => DY.Hash.hash (absB x)
  | .VerificationKey x => Signature.vk (absB x)
  | .Signature k n m => Signature.sign (absB k) (absB n) (absB m)

/-! ## Injectivity -/

/-- Which dylean constructor built a term. -/
private def tag (b : Bytes) : Nat :=
  if (b.view? Literal.Literal.SubF).isSome then 0
  else if (b.view? Concat.Concat.SubF).isSome then 1
  else if (b.view? Random.SubF).isSome then 2
  else if (b.view? Hash.Hash.SubF).isSome then 3
  else if (b.view? Signature.Vk.SubF).isSome then 4
  else 5

private theorem tag_literal (v : alloc.vec.Vec U8) : tag (literalOf v) = 0 := by
  with_unfolding_all rfl
private theorem tag_concat (a b : Bytes) : tag (Concat.concat a b) = 1 := by
  with_unfolding_all rfl
private theorem tag_random (t l : Nat) : tag (Random.makeRand t l) = 2 := by
  with_unfolding_all rfl
private theorem tag_hash (a : Bytes) : tag (DY.Hash.hash a) = 3 := by
  with_unfolding_all rfl
private theorem tag_vk (a : Bytes) : tag (Signature.vk a) = 4 := by
  with_unfolding_all rfl
private theorem tag_sign (k n m : Bytes) : tag (Signature.sign k n m) = 5 := by
  with_unfolding_all rfl

private theorem toUInt8_inj (x y : U8) (h : x.val.toUInt8 = y.val.toUInt8) : x = y := by
  have hx := x.hBounds; have hy := y.hBounds
  simp only [UScalarTy.U8_numBits_eq] at hx hy
  have : x.val = y.val := by
    have := congrArg UInt8.toNat h
    simpa [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this
  exact UScalar.eq_of_val_eq this

private theorem literalOf_inj (v w : alloc.vec.Vec U8) (h : literalOf v = literalOf w) : v = w := by
  have := congrArg Literal.bytesToLiteral h
  simp only [literalOf, Literal.bytesToLiteral_literalToBytes, Option.some.injEq, ByteArray.mk.injEq] at this
  have lists := congrArg Array.toList this
  simp only at lists
  apply alloc.vec.Vec.ext
  exact List.map_injective_iff.mpr (fun x y h => toUInt8_inj x y h) lists

private theorem concat_inj {a b c d : Bytes} (h : Concat.concat a b = Concat.concat c d) : a = c ∧ b = d := by
  have := congrArg (fun x => x.view? Concat.Concat.SubF) h
  simp only [Concat.concat, Concat.Concat.SubF.pack, BytesView.view_pack] at this
  simpa using this

private theorem hash_inj {a b : Bytes} (h : DY.Hash.hash a = DY.Hash.hash b) : a = b := by
  have := congrArg (fun x => x.view? Hash.Hash.SubF) h
  simp only [DY.Hash.hash, Hash.Hash.SubF.pack, BytesView.view_pack] at this
  simpa using this

private theorem vk_inj {a b : Bytes} (h : Signature.vk a = Signature.vk b) : a = b := by
  have := congrArg (fun x => x.view? Signature.Vk.SubF) h
  simp only [Signature.vk, Signature.Vk.SubF.pack, BytesView.view_pack] at this
  simpa using this

private theorem sign_inj {k n m k' n' m' : Bytes} (h : Signature.sign k n m = Signature.sign k' n' m') :
    k = k' ∧ n = n' ∧ m = m' := by
  have := congrArg (fun x => x.view? Signature.Sign.SubF) h
  simp only [Signature.sign, Signature.Sign.SubF.pack, BytesView.view_pack] at this
  simpa using this

private theorem random_inj {t l u m : Nat} (h : Random.makeRand t l = Random.makeRand u m) : t = u ∧ l = m := by
  have := congrArg (fun x => x.view? Random.SubF) h
  simp only [Random.makeRand, Random.Random.pack, BytesView.view_pack] at this
  simpa using this

/-- Close the cases where two different constructors give equal terms, and
unfold `absB` in the remaining case. -/
local macro "distinct_ctors" : tactic => `(tactic| all_goals first
  | (have tags := congrArg tag ‹absB _ = absB _›
     simp only [absB, tag_literal, tag_concat, tag_random, tag_hash, tag_vk, tag_sign] at tags
     exact absurd tags (by decide))
  | simp only [absB] at *)

theorem absB_inj : ∀ {a b : native.Bytes}, absB a = absB b → a = b := by
  intro a
  induction a with
  | Literal v => intro b h; cases b; distinct_ctors; exact congrArg _ (literalOf_inj _ _ h)
  | Concat a₁ a₂ ih₁ ih₂ =>
    intro b h; cases b; distinct_ctors
    obtain ⟨h₁, h₂⟩ := concat_inj h; rw [ih₁ h₁, ih₂ h₂]
  | Random t l =>
    intro b h; cases b; distinct_ctors
    obtain ⟨h₁, h₂⟩ := random_inj h
    rw [UScalar.eq_of_val_eq h₁, UScalar.eq_of_val_eq h₂]
  | Hash a ih => intro b h; cases b; distinct_ctors; rw [ih (hash_inj h)]
  | VerificationKey a ih => intro b h; cases b; distinct_ctors; rw [ih (vk_inj h)]
  | Signature k n m ihk ihn ihm =>
    intro b h; cases b; distinct_ctors
    obtain ⟨h₁, h₂, h₃⟩ := sign_inj h; rw [ihk h₁, ihn h₂, ihm h₃]

/-! ## Clone and equality -/

private theorem allM_ok {α} (f : α → Bool) (l : List α) :
    List.allM (fun x => (ok (f x) : Result Bool)) l = ok (l.all f) := by
  induction l with
  | nil => simp; rfl
  | cons x xs ih => by_cases h : f x <;> simp [h, ih]; rfl

theorem vec_u8_eq (v w : alloc.vec.Vec U8) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 v w = ok (decide (v.val = w.val)) := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  split
  · rename_i hlen
    simp only [liftFun2, core.cmp.impls.PartialEqU8.eq]
    rw [allM_ok (fun p : U8 × U8 => decide (p.1 = p.2))]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      apply List.ext_getElem hlen
      intro i h₁ h₂
      have mem : (List.zip v.val w.val)[i]'(by simp; omega) ∈ List.zip v.val w.val := List.getElem_mem _
      have := h _ mem
      simpa [List.getElem_zip] using this
    · intro h p hp
      rw [h] at hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      simp [List.getElem_zip]
  · rename_i hlen
    congr 1
    symm; simp only [decide_eq_false_iff_not]
    intro h; exact hlen (by simp [alloc.vec.Vec.length, h])

theorem vec_u8_clone (v : alloc.vec.Vec U8) :
    alloc.vec.CloneVec.clone core.clone.CloneU8 v ⦃ w => w = v ⦄ := by
  unfold alloc.vec.CloneVec.clone
  step with Slice.clone_spec (by intro x _; rfl) as ⟨s, hs⟩
  simp [← hs]

theorem bytes_clone (b : native.Bytes) :
    native.Bytes.Insts.CoreCloneClone.clone b ⦃ c => c = b ⦄ := by
  induction b with
  | Literal v => unfold native.Bytes.Insts.CoreCloneClone.clone; step with vec_u8_clone as ⟨w, hw⟩; simp [hw]
  | Concat a b iha ihb =>
    unfold native.Bytes.Insts.CoreCloneClone.clone
    step with iha as ⟨x, hx⟩; step with ihb as ⟨y, hy⟩; simp [hx, hy]
  | Random t l => unfold native.Bytes.Insts.CoreCloneClone.clone; simp [lift]
  | Hash a ih => unfold native.Bytes.Insts.CoreCloneClone.clone; step with ih as ⟨x, hx⟩; simp [hx]
  | VerificationKey a ih =>
    unfold native.Bytes.Insts.CoreCloneClone.clone; step with ih as ⟨x, hx⟩; simp [hx]
  | Signature k n m ihk ihn ihm =>
    unfold native.Bytes.Insts.CoreCloneClone.clone
    step with ihk as ⟨x, hx⟩; step with ihn as ⟨y, hy⟩; step with ihm as ⟨z, hz⟩; simp [hx, hy, hz]

/-- `==` on native terms decides equality. -/
theorem bytes_eq (a b : native.Bytes) :
    native.Bytes.Insts.CoreCmpPartialEqBytes.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  induction a generalizing b with
  | Literal v =>
    rcases b with w | _ | _ | _ | _ | _ <;> unfold native.Bytes.Insts.CoreCmpPartialEqBytes.eq <;> simp
    simp [vec_u8_eq, alloc.vec.Vec.ext_iff]
  | Concat a₁ a₂ ih₁ ih₂ =>
    rcases b with _ | ⟨c, d⟩ | _ | _ | _ | _ <;> unfold native.Bytes.Insts.CoreCmpPartialEqBytes.eq <;> simp only
    all_goals try simp
    step with ih₁ c as ⟨x, hx⟩
    by_cases h : a₁ = c
    · have : x = true := hx.mpr h
      simp only [this, ↓reduceIte]
      step with ih₂ d as ⟨y, hy⟩
      simp [hy, h]
    · have : x = false := by simpa [h] using hx
      simp [this, h]
  | Random t l =>
    rcases b with _ | _ | ⟨u, m⟩ | _ | _ | _ <;> unfold native.Bytes.Insts.CoreCmpPartialEqBytes.eq <;> simp
    split <;> simp_all
  | Hash a ih =>
    rcases b with _ | _ | _ | c | _ | _ <;> unfold native.Bytes.Insts.CoreCmpPartialEqBytes.eq <;> simp only
    all_goals try simp
    step with ih c as ⟨x, hx⟩; simp [hx]
  | VerificationKey a ih =>
    rcases b with _ | _ | _ | _ | c | _ <;> unfold native.Bytes.Insts.CoreCmpPartialEqBytes.eq <;> simp only
    all_goals try simp
    step with ih c as ⟨x, hx⟩; simp [hx]
  | Signature k n m ihk ihn ihm =>
    rcases b with _ | _ | _ | _ | _ | ⟨k', n', m'⟩ <;> unfold native.Bytes.Insts.CoreCmpPartialEqBytes.eq <;>
      simp only
    all_goals try simp
    step with ihk k' as ⟨x, hx⟩
    by_cases h₁ : k = k'
    · have : x = true := hx.mpr h₁
      simp only [this, ↓reduceIte]
      step with ihn n' as ⟨y, hy⟩
      by_cases h₂ : n = n'
      · have : y = true := hy.mpr h₂
        simp only [this, ↓reduceIte]
        step with ihm m' as ⟨z, hz⟩
        simp [hz, h₁, h₂]
      · have : y = false := by simpa [h₂] using hy
        simp [this, h₂]
    · have : x = false := by simpa [h₁] using hx
      simp [this, h₁]

/-! ## Counts -/

/-- The number that a count stands for. -/
def countVal : native.Count → Nat
  | .Zero => 0
  | .More low high => low.val + 2^31 * countVal high

/-- Every group is below 2^31, and the highest group is not zero. -/
def CountWF : native.Count → Prop
  | .Zero => True
  | .More low high => low.val < 2^31 ∧ CountWF high ∧ (high = .Zero → low.val ≠ 0)

private theorem countVal_zero_iff {c : native.Count} (hc : CountWF c) : countVal c = 0 ↔ c = .Zero := by
  induction c with
  | Zero => simp [countVal]
  | More low high ih =>
    simp only [CountWF] at hc
    obtain ⟨_, hh, hnz⟩ := hc
    simp only [countVal, reduceCtorEq, iff_false]
    intro h
    have h1 : low.val = 0 := by omega
    have h2 : countVal high = 0 := by omega
    exact hnz ((ih hh).mp h2) h1

/-- A count in canonical form is determined by its number. -/
theorem count_unique {a b : native.Count} (ha : CountWF a) (hb : CountWF b)
    (h : countVal a = countVal b) : a = b := by
  induction a generalizing b with
  | Zero => exact ((countVal_zero_iff hb).mp (by simpa [countVal] using h.symm)).symm
  | More low high ih =>
    cases b with
    | Zero => exact absurd ((countVal_zero_iff ha).mp (by simpa [countVal] using h)) (by simp)
    | More low' high' =>
      simp only [CountWF] at ha hb
      simp only [countVal] at h
      have hl : low.val = low'.val := by omega
      have hh : countVal high = countVal high' := by omega
      rw [UScalar.eq_of_val_eq hl, ih ha.2.1 hb.2.1 hh]

theorem group_spec (low : U32) (high : native.Count) (hl : low.val < 2^31) (hh : CountWF high) :
    native.Count.group low high ⦃ c => CountWF c ∧ countVal c = low.val + 2^31 * countVal high ⦄ := by
  unfold native.Count.group
  by_cases h0 : low = 0#u32
  · subst h0
    cases high with
    | Zero => simp [CountWF, countVal]
    | More l h => simpa [CountWF, countVal] using hh
  · have hv : low.val ≠ 0 := fun hv => h0 (UScalar.eq_of_val_eq (by simpa using hv))
    simp only [h0, ↓reduceIte, WP.spec_ok, CountWF, countVal]
    exact ⟨⟨hl, hh, fun _ => hv⟩, by simp⟩

theorem low_spec (c : native.Count) (hc : CountWF c) :
    native.Count.low c ⦃ l => l.val = countVal c % 2^31 ⦄ := by
  unfold native.Count.low
  cases c with
  | Zero => simp [countVal]
  | More low high => simp only [CountWF] at hc; simp only [WP.spec_ok, countVal]; omega

theorem high_spec (c : native.Count) (hc : CountWF c) :
    native.Count.high c ⦃ h => CountWF h ∧ countVal h = countVal c / 2^31 ⦄ := by
  unfold native.Count.high
  cases c with
  | Zero => simp [CountWF, countVal]
  | More low high => simp only [CountWF] at hc; simp only [WP.spec_ok, countVal]; exact ⟨hc.2.1, by omega⟩

theorem from_usize_spec (n : Usize) :
    native.Count.from_usize n ⦃ c => CountWF c ∧ countVal c = n.val ⦄ := by
  generalize hv : n.val = v
  induction v using Nat.strong_induction_on generalizing n with
  | h v ih =>
    unfold native.Count.from_usize
    by_cases h0 : n = 0#usize
    · subst h0; simp_all [CountWF, countVal]
    · have npos : 0 < n.val := by
        rcases Nat.eq_zero_or_pos n.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) h0
        · exact h
      simp only [h0, ↓reduceIte, lift, bind_ok]
      step as ⟨q, hq, _⟩
      case hy => cases System.Platform.numBits_eq <;> simp [*]
      have hq' : q.val = n.val / 2^31 := by rw [hq]; simp [Nat.shiftRight_eq_div_pow]
      step with ih q.val (by omega) q rfl as ⟨c, hc, hcv⟩
      have mask : ((UScalar.cast .U32 (n &&& 2147483647#usize)) : U32).val = n.val % 2^31 := by
        rw [UScalar.cast_val_eq, UScalar.val_and]
        have : (2147483647#usize).val = 2^31 - 1 := by simp
        rw [this, Nat.and_two_pow_sub_one_eq_mod]
        simp only [UScalarTy.numBits]
        omega
      step with group_spec _ _ (by rw [mask]; omega) hc as ⟨r, hr, hrv⟩
      refine ⟨hr, ?_⟩
      rw [hrv, mask, hcv, hq']
      omega

private theorem mask31 (x : U32) : (x &&& 2147483647#u32).val = x.val % 2^31 := by
  rw [UScalar.val_and]
  have : (2147483647#u32).val = 2^31 - 1 := by simp
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

private theorem countVal_pos {c : native.Count} (hc : CountWF c) (h : c ≠ .Zero) : 0 < countVal c := by
  rcases Nat.eq_zero_or_pos (countVal c) with z | p
  · exact absurd ((countVal_zero_iff hc).mp z) h
  · exact p

/-- `add a b carry` is `a + b + carry`. -/
theorem add_spec (a b : native.Count) (carry : U32) (ha : CountWF a) (hb : CountWF b) (hc : carry.val ≤ 1) :
    native.Count.add a b carry ⦃ c => CountWF c ∧ countVal c = countVal a + countVal b + carry.val ⦄ := by
  generalize hn : countVal a + countVal b + carry.val = n
  induction n using Nat.strong_induction_on generalizing a b carry with
  | h n ih =>
    unfold native.Count.add
    by_cases n0 : n = 0
    · have a0 : a = .Zero := (countVal_zero_iff ha).mp (by omega)
      have b0 : b = .Zero := (countVal_zero_iff hb).mp (by omega)
      have c0 : carry = 0#u32 := UScalar.eq_of_val_eq (by simp; omega)
      subst a0 b0 c0; simp [CountWF, countVal]; omega
    rcases a with _ | ⟨la, ha'⟩ <;> rcases b with _ | ⟨lb, hb'⟩ <;>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    all_goals try (
      have c0 : carry ≠ 0#u32 := fun e => n0 (by subst e; simp [countVal] at hn; omega)
      simp only [c0, ↓reduceIte])
    all_goals
      simp only [countVal] at hn
      step with low_spec _ ha as ⟨i, hi⟩
      step with low_spec _ hb as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨sum, hsum⟩
      simp only [lift, bind_ok]
      step with high_spec _ ha as ⟨c, hcw, hcv⟩
      step with high_spec _ hb as ⟨c1, hc1w, hc1v⟩
      step as ⟨i4, hi4, _⟩
      have hi4' : i4.val = sum.val / 2^31 := by rw [hi4]; simp [Nat.shiftRight_eq_div_pow]
      simp only [countVal] at hi hi1 hcv hc1v
      step with ih (countVal c + countVal c1 + i4.val) (by omega) c c1 i4 hcw hc1w (by omega) rfl
        as ⟨c2, hc2w, hc2v⟩
      step with group_spec (sum &&& 2147483647#u32) c2 (by rw [mask31]; omega) hc2w as ⟨r, hrw, hrv⟩
      exact ⟨hrw, by rw [hrv, mask31, hc2v, hcv, hc1v, hi4']; omega⟩

/-- `==` on counts compares their forms. -/
theorem count_eq (a b : native.Count) :
    native.Count.Insts.CoreCmpPartialEqCount.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  induction a generalizing b with
  | Zero => cases b <;> unfold native.Count.Insts.CoreCmpPartialEqCount.eq <;> simp
  | More l h ih =>
    rcases b with _ | ⟨l', h'⟩ <;> unfold native.Count.Insts.CoreCmpPartialEqCount.eq <;> simp only
    · simp
    by_cases hl : l = l'
    · simp only [hl, ↓reduceIte]
      step with ih h' as ⟨x, hx⟩
      simp [hx]
    · simp [hl]

/-- `to_usize` succeeds exactly when the number fits in `usize`. -/
theorem to_usize_spec (c : native.Count) (hc : CountWF c) :
    native.Count.to_usize c ⦃ o => match o with
      | none => Usize.max < countVal c
      | some n => n.val = countVal c ⦄ := by
  have maxc : Usize.max = 2^32 - 1 ∨ Usize.max = 2^64 - 1 := by
    rw [Usize.max_def, Usize.numBits_def]; simp only [UScalarTy.numBits]
    cases System.Platform.numBits_eq <;> simp_all
  induction c with
  | Zero => unfold native.Count.to_usize; simp [countVal]
  | More low high ih =>
    simp only [CountWF] at hc
    obtain ⟨hl, hh, _⟩ := hc
    unfold native.Count.to_usize
    step with ih hh as ⟨o, ho⟩
    rcases o with _ | h1
    · simp only [countVal] at ho ⊢; simp; omega
    simp only at ho
    step as ⟨m, hm, _⟩
    case hy => cases System.Platform.numBits_eq <;> simp [*]
    have hm' : m.val = Usize.max / 2^31 := by
      rw [hm]; simp [Nat.shiftRight_eq_div_pow]
    by_cases big : h1 > m
    · have : h1.val > m.val := big
      simp only [big, ↓reduceIte, WP.spec_ok, countVal]; omega
    · have small : h1.val ≤ Usize.max / 2^31 := by
        have : ¬ h1.val > m.val := big; omega
      simp only [big, ↓reduceIte]
      step as ⟨s, hs, _⟩
      case hy => cases System.Platform.numBits_eq <;> simp [*]
      simp only [lift, bind_ok, WP.spec_ok, countVal, UScalar.val_or]
      have hcast : (UScalar.cast .Usize low).val = low.val := by
        rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
        have : low.val < 2^31 := hl
        simp only [UScalarTy.numBits]; cases System.Platform.numBits_eq <;> simp_all <;> omega
      have size : Usize.size = Usize.max + 1 := by
        rw [Usize.size_def, Usize.max_def]; have := Nat.two_pow_pos Usize.numBits; omega
      have hs' : s.val = h1.val * 2^31 := by
        rw [hs, Nat.shiftLeft_eq, size]
        apply Nat.mod_eq_of_lt
        omega
      have hor : h1.val * 2^31 ||| low.val = h1.val * 2^31 + low.val := by
        rw [← Nat.shiftLeft_eq]; exact (Nat.shiftLeft_add_eq_or_of_lt hl h1.val).symm
      rw [hcast, hs', hor]
      omega

/-! ## Lengths -/

private theorem length_random (t l : Nat) : Bytes.length (Random.makeRand t l) = l := by
  simp only [Random.makeRand]; grind [Random.Random.length]
private theorem length_vk (x : Bytes) : Bytes.length (Signature.vk x) = 32 := by
  simp only [Signature.vk]; grind [Signature.Vk.SubF.length]
private theorem length_sign (k n m : Bytes) : Bytes.length (Signature.sign k n m) = 64 := by
  simp only [Signature.sign]; grind [Signature.Sign.SubF.length]
private theorem length_hash (x : Bytes) : Bytes.length (DY.Hash.hash x) = 32 := by
  rw [Hash.length_hash]; rfl
private theorem length_literal (v : alloc.vec.Vec U8) : Bytes.length (literalOf v) = v.val.length := by
  simp [literalOf, Literal.length_literalToBytes, ByteArray.size]

/-- The native length is dylean's length. -/
theorem length_spec (b : native.Bytes) :
    native.Bytes.length b ⦃ c => CountWF c ∧ countVal c = Bytes.length (absB b) ⦄ := by
  induction b with
  | Literal v =>
    unfold native.Bytes.length
    step with from_usize_spec as ⟨c, hcw, hcv⟩
    exact ⟨hcw, by rw [hcv, absB, length_literal]; simp⟩
  | Concat a b iha ihb =>
    unfold native.Bytes.length
    step with iha as ⟨c, hcw, hcv⟩
    step with ihb as ⟨c1, hc1w, hc1v⟩
    step with add_spec c c1 0#u32 hcw hc1w (by simp) as ⟨r, hrw, hrv⟩
    exact ⟨hrw, by rw [hrv, hcv, hc1v, absB, Concat.length_concat]; simp⟩
  | Random t l =>
    unfold native.Bytes.length
    step with from_usize_spec as ⟨c, hcw, hcv⟩
    exact ⟨hcw, by rw [hcv, absB, length_random]⟩
  | Hash x _ =>
    unfold native.Bytes.length
    step with from_usize_spec as ⟨c, hcw, hcv⟩
    exact ⟨hcw, by rw [hcv, absB, length_hash]⟩
  | VerificationKey x _ =>
    unfold native.Bytes.length
    step with from_usize_spec as ⟨c, hcw, hcv⟩
    exact ⟨hcw, by rw [hcv, absB, length_vk]⟩
  | Signature k n m _ _ _ =>
    unfold native.Bytes.length
    step with from_usize_spec as ⟨c, hcw, hcv⟩
    exact ⟨hcw, by rw [hcv, absB, length_sign]⟩

end examples.merkle_authentication
