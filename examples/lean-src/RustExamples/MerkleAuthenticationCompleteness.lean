module

public import RustExamples.MerkleAuthentication.NativeTrace
import all RustExamples.MerkleAuthentication.NativeBytes
import all RustExamples.MerkleAuthentication.NativeTrace
import all Examples.MerkleTree.Instance
import all DY.Bytes.AttackerKnowledge
import all DY.Trace.BaseAttackerKnowledge
import all DY.Actions.Network
import all DY.Actions.Random
import all DY.Actions.ProtocolEvent
import all DY.Actions.PersistentLocalState
import all DY.Actions.PersistentGlobalState
import all DY.Actions.LongTermKeys
import all DY.EquationalTheory.Literal
import all DY.EquationalTheory.Concat
import all DY.EquationalTheory.Hash
import all DY.EquationalTheory.Sign

/-! Completeness of the Rust attacker recipes for dylean's attacker knowledge.

`derive_spec` shows that each recipe gives a native term whose image the
attacker knows. This module shows the converse: each byte string that the
attacker knows in the image of a native trace is the image of a term that some
recipe derives. Rust values are finite, so the statement has two bounds that
dylean does not have. A trace position must fit in a `usize`, and each literal
that the attacker builds must fit in a `Vec<u8>`.

`BoundedKnows` is dylean's least fixpoint for `AttackerKnows` with one added
condition: a derived literal has at most `Usize.max` bytes. `boundedKnows_attackerKnows`
shows that it is contained in `AttackerKnows`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

open DY DY.Example.MerkleTree
open Aeneas Aeneas.Std Result

namespace examples.merkle_authentication

/-- A literal fits in a Rust `Vec<u8>`. Non-literal bytes satisfy this trivially. -/
public def SmallLiteral (b : Bytes) : Prop :=
  ∀ lit : ByteArray, b = Literal.literalToBytes lit → lit.size ≤ Usize.max

/-- One step of dylean's attacker knowledge (deduction rules or base knowledge),
restricted to literals that fit in a `Vec<u8>`. -/
public def boundedStep (tr : ExecTrace) (p : Bytes → Prop) (b : Bytes) : Prop :=
  (AttackerKnowledge.attackerKnowledge.pred p b ∨ tr.BaseAttackerKnows b) ∧ SmallLiteral b

public def BoundedKnows (tr : ExecTrace) (b : Bytes) : Prop :=
  Fixpoint.mkLeastFixpoint (boundedStep tr) b

/-- A recipe evaluates, on the native trace, to a term with these bytes as image. -/
public def Derivable (t : native.Trace RustString) (b : Bytes) : Prop :=
  ∃ r, roles.derive NDed t r ⦃ o => ∃ c, o = some c ∧ absB c = b ⦄

private theorem boundedStep_mono (tr : ExecTrace) : Fixpoint.IsMonotonic (boundedStep tr) := by
  intro s1 s2 le b ⟨h, small⟩
  refine ⟨?_, small⟩
  rcases h with h | h
  · exact Or.inl (AttackerKnowledge.attackerKnowledge.pred_isMonotonic s1 s2 le b h)
  · exact Or.inr h

/-- `BoundedKnows` adds a condition to dylean's attacker knowledge and removes none. -/
public theorem boundedKnows_attackerKnows (tr : ExecTrace) (b : Bytes) (h : BoundedKnows tr b) :
    b.AttackerKnows tr := by
  refine Fixpoint.mkLeastFixpoint_is_least (boundedStep tr) (boundedStep_mono tr)
    (Bytes.AttackerKnows · tr) ?_ b h
  rintro x ⟨hx | hx, -⟩
  · exact Bytes.AttackerKnows.prove AttackerKnowledge.attackerKnowledge x tr hx
  · exact Bytes.AttackerKnows.prove_from_base x tr hx

/-! Base knowledge. Only network entries reveal bytes to the attacker. -/

macro "base_simp" : tactic => `(tactic| simp [SubBaseAttackerKnowledge.combine,
  PersistentLocalState.CompromisableState.baseAttackerKnowledge,
  PersistentLocalState.CompromisableState.baseAttackerKnowledge.internal,
  PersistentLocalState.State.baseAttackerKnowledge, PersistentLocalState.State.baseAttackerKnowledge.internal,
  PersistentLocalState.Compromise.baseAttackerKnowledge, PersistentLocalState.Compromise.baseAttackerKnowledge.internal,
  PersistentGlobalState.CompromisableState.baseAttackerKnowledge,
  PersistentGlobalState.CompromisableState.baseAttackerKnowledge.internal,
  PersistentGlobalState.State.baseAttackerKnowledge,
  PersistentGlobalState.Compromise.baseAttackerKnowledge, PersistentGlobalState.Compromise.baseAttackerKnowledge.internal,
  ProtocolEvent.baseAttackerKnowledge,
  LongTermKeys.baseAttackerKnowledge.internal] at *)

private theorem base_is_message (tr : ExecTrace) (b : Bytes) (h : tr.BaseAttackerKnows b) :
    ∃ i, i < tr.length ∧ tr.getMessageSentAt i = some b := by
  obtain ⟨i, hi, h⟩ := h
  generalize he : tr.at i hi = e at h
  obtain ⟨id, entry⟩ := e
  change baseAttackerKnowledge.attackerKnows _ _ b at h
  simp only [baseAttackerKnowledge, SubBaseAttackerKnowledge.combine, baseAttackerKnowledge.internal] at h
  fin_cases id
  · refine ⟨i, hi, ?_⟩
    simp [Network.baseAttackerKnowledge] at h
    subst h
    simp [Trace.getMessageSentAt, Trace.at?, hi, he]
    rfl
  · simp [Random.baseAttackerKnowledge] at h
  · simp [ProtocolEvent.baseAttackerKnowledge] at h
  all_goals
    obtain ⟨id2, entry2⟩ := entry
    simp [PersistentLocalState.CompromisableState.baseAttackerKnowledge, LongTermKeys.baseAttackerKnowledge,
      SubBaseAttackerKnowledge.combine] at h
    fin_cases id2
  all_goals obtain ⟨id3, entry3⟩ := entry2
  all_goals base_simp
  all_goals fin_cases id3
  all_goals obtain ⟨id4, entry4⟩ := entry3
  all_goals base_simp
  all_goals fin_cases id4
  all_goals obtain ⟨id5, entry5⟩ := entry4
  all_goals base_simp
  all_goals fin_cases id5
  all_goals simp at h

private theorem derivable_receive (t : native.Trace RustString) (i : Nat) (hi : i ≤ Usize.max) (b : Bytes)
    (h : (absT t).getMessageSentAt i = some b) : Derivable t b := by
  have hb : i < 2 ^ UScalarTy.Usize.numBits := by
    have h1 := Usize.max_def; have h2 := Usize.numBits_def
    have : 0 < 2 ^ Usize.numBits := Nat.two_pow_pos _
    rw [h2] at h1 this; omega
  simp only [Trace.getMessageSentAt, at?_absT] at h
  generalize he : t.entries.val[i]? = e at h
  rcases e with _ | e
  · simp at h
  cases e <;> simp [proj_network] at h
  rename_i c
  refine ⟨.Receive (UScalar.ofNatCore i hb), ?_⟩
  unfold roles.derive
  simp only [NDed, native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes,
    native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes.receive, native.receive, get_val,
    bind_ok, UScalar.ofNatCore_val_eq, he]
  step with bytes_clone as ⟨d, hd⟩
  exact ⟨d, rfl, by rw [hd, h]⟩

private theorem derivable_literal (t : native.Trace RustString) (lit : ByteArray) (hs : lit.size ≤ Usize.max) :
    Derivable t (Literal.literalToBytes lit) := by
  have hl : (lit.data.toList.map u8).length ≤ Usize.max := by simp; exact hs
  refine ⟨.Literal (alloc.vec.Vec.from _ hl), ?_⟩
  unfold roles.derive
  simp only [NDed, native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes,
    native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes.literal]
  step with alloc.slice.Slice.to_vec_spec core.clone.CloneU8 _ (by intro x _; rfl) as ⟨w, hw⟩
  refine ⟨_, rfl, ?_⟩
  have : (fun x : U8 => x.val.toUInt8) ∘ u8 = id := by
    funext x; simp [u8, UScalar.ofNatCore_val_eq, Nat.toUInt8, UInt8.ofNat_toNat]
  have hv : w.val = lit.data.toList.map u8 := by
    simp only [alloc.vec.Vec.val, ← hw, alloc.vec.Vec.deref, alloc.vec.Vec.from]; simp
  simp [absB, literalOf, hv, List.map_map, this]

private theorem absB_concat_inv (c : native.Bytes) (l r : Bytes) (h : absB c = Concat.concat l r) :
    ∃ cl cr, c = .Concat cl cr ∧ absB cl = l ∧ absB cr = r := by
  cases c
  case Concat cl cr =>
    obtain ⟨h1, h2⟩ := concat_inj h
    exact ⟨cl, cr, rfl, h1, h2⟩
  all_goals
    have := congrArg tag h
    simp only [absB, tag_literal, tag_concat, tag_random, tag_hash, tag_vk, tag_sign] at this
    exact absurd this (by decide)

private theorem derivable_rule (t : native.Trace RustString) (b : Bytes)
    (h : AttackerKnowledge.attackerKnowledge.pred (Derivable t) b)
    (lit_ok : ∀ lit, b = Literal.literalToBytes lit → Derivable t b) : Derivable t b := by
  change attackerKnowledge.pred _ b at h
  simp only [attackerKnowledge, SubAttackerKnowledge.combine, Fixpoint.combine, attackerKnowledge.internal] at h
  obtain ⟨id, h⟩ := h
  fin_cases id
  all_goals simp [Literal.attackerKnowledge, Literal.attackerKnowledge.internal, Concat.attackerKnowledge,
    Concat.attackerKnowledge.internal, Hash.attackerKnowledge, Hash.attackerKnowledge.internal,
    Signature.attackerKnowledge, Signature.attackerKnowledge.internal, Random.attackerKnowledge,
    Random.attKnowsRand, SubAttackerKnowledge.combine', Fixpoint.combine] at h
  · simp [Literal.literalToBytes.attackerKnowledge] at h
    obtain ⟨lit, rfl⟩ := h
    exact lit_ok lit rfl
  · obtain ⟨id, h⟩ := h
    fin_cases id
    · simp [Concat.concat.attackerKnowledge] at h
      obtain ⟨l, r, rfl, ⟨rl, hl⟩, ⟨rr, hr⟩⟩ := h
      refine ⟨.Concat rl rr, ?_⟩
      unfold roles.derive
      step with hl as ⟨o, cl, ho, hcl⟩
      subst ho
      step with hr as ⟨o1, cr, ho1, hcr⟩
      subst ho1
      simp only [NDed, native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes,
        native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes.concat, native.Bytes.pair, bind_ok,
        WP.spec_ok]
      exact ⟨_, rfl, by simp [absB, hcl, hcr]⟩
    · simp [Concat.splitLeft.attackerKnowledge] at h
      obtain ⟨inp, ⟨rhs, i, hs⟩, ⟨r, hr⟩⟩ := h
      refine ⟨.Left r, ?_⟩
      unfold roles.derive
      step with hr as ⟨o, c, ho, hc⟩
      subst ho
      have heq := Concat.concat_split _ _ _ _ hs.symm
      obtain ⟨cl, cr, rfl, hl, -⟩ := absB_concat_inv c _ _ (hc.trans heq.symm)
      simp [NDed, native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes,
        native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes.split, hl]
    · simp [Concat.splitRight.attackerKnowledge] at h
      obtain ⟨inp, ⟨lhs, i, hs⟩, ⟨r, hr⟩⟩ := h
      refine ⟨.Right r, ?_⟩
      unfold roles.derive
      step with hr as ⟨o, c, ho, hc⟩
      subst ho
      have heq := Concat.concat_split _ _ _ _ hs.symm
      obtain ⟨cl, cr, rfl, -, hr'⟩ := absB_concat_inv c _ _ (hc.trans heq.symm)
      simp [NDed, native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes,
        native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes.split, hr']
  · simp [Hash.hash.attackerKnowledge] at h
    obtain ⟨x, rfl, ⟨rx, hx⟩⟩ := h
    refine ⟨.Hash rx, ?_⟩
    unfold roles.derive
    step with hx as ⟨o, c, ho, hc⟩
    subst ho
    simp only [NDed, native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes,
      native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes.hash, bind_ok, WP.spec_ok]
    exact ⟨_, rfl, by simp [absB, hc]⟩
  · simp [Signature.vk.attackerKnowledge, Signature.sign.attackerKnowledge] at h
    rcases h with ⟨x, rfl, ⟨rx, hx⟩⟩ | ⟨k, n, m, rfl, ⟨rk, hk⟩, ⟨rn, hn⟩, ⟨rm, hm⟩⟩
    · refine ⟨.VerificationKey rx, ?_⟩
      unfold roles.derive
      step with hx as ⟨o, c, ho, hc⟩
      subst ho
      simp only [NDed, native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes,
        native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes.vk, bind_ok, WP.spec_ok]
      exact ⟨_, rfl, by simp [absB, hc]⟩
    · refine ⟨.Sign rk rn rm, ?_⟩
      unfold roles.derive
      step with hk as ⟨o, ck, ho, hck⟩
      subst ho
      step with hn as ⟨o1, cn, ho1, hcn⟩
      subst ho1
      step with hm as ⟨o2, cm, ho2, hcm⟩
      subst ho2
      simp only [NDed, native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes,
        native.Trace.Insts.ExamplesMerkle_authenticationRolesDeductionsBytes.sign, bind_ok, WP.spec_ok]
      exact ⟨_, rfl, by simp [absB, hck, hcn, hcm]⟩

/-- Every byte string that the attacker knows under the Rust size bounds is
the image of a term that a recipe derives on the native trace. Thus
`Action::Send` can publish every message that dylean's `Network.reachability`
permits, under the same bounds. -/
public theorem derive_complete (t : native.Trace RustString) (positions : (absT t).length ≤ Usize.max + 1)
    (b : Bytes) (known : BoundedKnows (absT t) b) : Derivable t b := by
  refine Fixpoint.mkLeastFixpoint_is_least (boundedStep (absT t)) (boundedStep_mono (absT t)) (Derivable t) ?_ b known
  rintro x ⟨hx | hx, small⟩
  · exact derivable_rule t x hx (fun lit eq => eq ▸ derivable_literal t lit (small lit eq))
  · obtain ⟨i, hi, sent⟩ := base_is_message (absT t) x hx
    exact derivable_receive t i (by omega) x sent

/-- info: 'examples.merkle_authentication.derive_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms derive_complete

end examples.merkle_authentication
