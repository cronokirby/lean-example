module

public import RustExamples.Gen.Specs
public import RustExamples.MerkleAuthentication.NativeRoles
import all RustExamples.MerkleAuthentication.NativeBytes
import all RustExamples.MerkleAuthentication.NativeTrace
import all RustExamples.MerkleAuthentication.NativeRoles
import all DY.Actions.ProtocolEvent
import all DY.Actions.LongTermKeys
import all DY.Actions.PersistentLocalState
import all DY.Actions.PersistentGlobalState

/-! The Rust contract `client_authentication` for the native instance.

`execute` with the native instance gives a native trace whose image under
`absT` is a reachable dylean trace. The Rust history check on the native trace
reads the same events as on that dylean trace, and dylean's theorem gives the
witness for each acceptance. -/
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

open DY DY.Example.MerkleTree

namespace examples.merkle_authentication

/-- `==` that decides equality, for the dylean side of the proof. -/
private def decEq (α : Type) [DecidableEq α] : core.cmp.PartialEq α α where
  eq a b := ok (decide (a = b))

private abbrev Compromise := KeyLeak

private abbrev ReachableTrace := { tr : ExecTrace // tr.Reachable reachability }
private structure TraceQuery where
  trace : ReachableTrace
  server : Participant
  element : Bytes

private def keyLeak (q : TraceQuery) (t : Nat) : Prop :=
  ∃ sk : Bytes, q.trace.val.EventLoggedAt (⟨⟨q.server, ⟨sk⟩⟩⟩ : Compromise) t

private noncomputable def observation (q : TraceQuery) (t : Nat) : Observation := by
  classical
  exact if keyLeak q t then .KeyCompromised
  else if q.trace.val.EventLoggedAt (.ServerAuthenticated q.server q.element : TheEvent) t then .Authenticated
  else if q.trace.val.EventLoggedAt (.ClientAccept q.server q.element : TheEvent) t then .Accepted
  else .Other

/-- A trace position holds one entry, so it cannot hold both a protocol event
and a compromise event. -/
private theorem event_excludes_compromise (tr : ExecTrace) (t : Nat) (event : TheEvent)
    (c : Compromise) (logged : tr.EventLoggedAt event t) : ¬ tr.EventLoggedAt c t := by
  intro leaked
  rw [Trace.EventLoggedAt, Trace.at?_eq_some] at logged leaked
  obtain ⟨ht, eq₁⟩ := logged
  obtain ⟨_, eq₂⟩ := leaked
  have eq := eq₁.symm.trans eq₂
  have different : (TraceEntryHas.inj (α := ExecTrace.Entry) (ProtocolEvent.ExecEntryT.mk event)) ≠
      TraceEntryHas.inj (ProtocolEvent.ExecEntryT.mk c) := by
    intro h
    injection h with tags
    contradiction
  exact different eq

private theorem event_excludes_leak (q : TraceQuery) (t : Nat) (event : TheEvent)
    (logged : q.trace.val.EventLoggedAt event t) : ¬ keyLeak q t := by
  rintro ⟨sk, leaked⟩
  exact event_excludes_compromise _ t event _ logged leaked

private theorem accept_iff (q : TraceQuery) (t : Nat) :
    observation q t = .Accepted ↔ q.trace.val.EventLoggedAt (TheEvent.ClientAccept q.server q.element) t := by
  constructor
  · unfold observation
    repeat' split
    all_goals grind
  · intro h
    have hn := event_excludes_leak q t _ h
    have other : ¬ q.trace.val.EventLoggedAt (TheEvent.ServerAuthenticated q.server q.element) t := by
      rw [Trace.EventLoggedAt_eq_getEventAt] at h ⊢
      grind
    simp [observation, hn, other, h]

private theorem classify_eq (q : TraceQuery) (t : Nat) :
    classify (decEq Participant) (decEq Bytes) (readEvent q.trace.val t) q.server q.element =
      ok (observation q t) := by
  classical
  unfold readEvent observation keyLeak
  simp only [Trace.EventLoggedAt_eq_getEventAt]
  cases hc : q.trace.val.getEventAt Compromise t with
  | some e =>
    have none : q.trace.val.getEventAt TheEvent t = none := by
      cases he : q.trace.val.getEventAt TheEvent t with
      | none => rfl
      | some ev =>
        exact (event_excludes_compromise _ t ev e (by rw [Trace.EventLoggedAt_eq_getEventAt]; exact he)
          (by rw [Trace.EventLoggedAt_eq_getEventAt]; exact hc)).elim
    obtain ⟨⟨s,⟨sk⟩⟩⟩ := e
    simp [classify, decEq, none]; grind
  | none =>
    cases he : q.trace.val.getEventAt TheEvent t
    case' some e => cases e
    all_goals first | solve | simp [classify, decEq] | (simp [classify, decEq]; grind)

private theorem runStep_reachable {tr : ExecTrace} (reachable : tr.Reachable reachability)
    (config : ReachabilityConfig) [ReachabilityConfig.Has config reachability] (input : config.Input)
    (enabled : config.PreCond input tr) : (runStep config input tr).Reachable reachability := by
  unfold runStep
  rw [ReachabilityConfig.Has.pf_step config reachability]
  exact Trace.Reachable.Step _ ((ReachabilityConfig.Has.pf_pre input _).mp enabled) reachable

private def priorWitness (q : TraceQuery) (t : Nat) : Prop :=
  ∃ j < t, observation q j = .Authenticated ∨ observation q j = .KeyCompromised

private theorem prior_succ (q : TraceQuery) (n : Nat) :
    priorWitness q (n + 1) ↔ priorWitness q n ∨
      observation q n = .Authenticated ∨ observation q n = .KeyCompromised := by
  unfold priorWitness
  constructor
  · rintro ⟨i, hi, hw⟩
    by_cases eq : i = n
    · subst i; exact Or.inr hw
    · exact Or.inl ⟨i, by omega, hw⟩
  · rintro (⟨i, hi, hw⟩ | hw)
    · exact ⟨i, by omega, hw⟩
    · exact ⟨n, by omega, hw⟩

private theorem prefix_logged {E : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT E)]
    (tr : ExecTrace) (t : Nat) (e : E) :
    (tr.prefix t).EventLogged e ↔ ∃ j < t, tr.EventLoggedAt e j := by
  constructor
  · rintro ⟨j, he⟩
    have hj := Trace.EventLoggedAt_implies_i_le_length _ _ _ he
    rw [Trace.prefix_length] at hj
    exact ⟨j, by omega, Trace.EventLoggedAt_le _ _ _ _ (Trace.prefix_le_self ..) he⟩
  · rintro ⟨j, hj, he⟩
    have hj' := Trace.EventLoggedAt_implies_i_le_length _ _ _ he
    exact ⟨j, Trace.EventLoggedAt_le' _ _ _ _ (by rw [Trace.prefix_length]; omega)
      (Trace.prefix_le_self ..) he⟩

/-- Both directions ensure that the Rust prefix test accepts exactly the two
witnesses in the upstream statement, including compromise of any server key. -/
private theorem prefix_witness_iff (q : TraceQuery) (t : Nat) :
    (∃ j < t, observation q j = .Authenticated ∨ observation q j = .KeyCompromised) ↔
    (q.trace.val.prefix t).EventLogged (TheEvent.ServerAuthenticated q.server q.element) ∨
      ∃ pk, LongTermKeys.LongTermKeyCompromised "MerkleTree PKI" q.server pk (q.trace.val.prefix t) := by
  simp only [LongTermKeys.LongTermKeyCompromised, PersistentLocalState.LocalStateCompromised,
    PersistentGlobalState.GlobalStateCompromised, prefix_logged]
  constructor
  · rintro ⟨j, before, witness⟩
    by_cases leak : keyLeak q j
    · obtain ⟨sk, logged⟩ := leak
      exact Or.inr ⟨_, sk, rfl, j, before, logged⟩
    · left
      refine ⟨j, before, ?_⟩
      unfold observation at witness
      repeat' split at witness
      all_goals grind
  · rintro (⟨j, before, logged⟩ | ⟨_, sk, _, j, before, logged⟩)
    · exact ⟨j, before, by by_cases leak : keyLeak q j <;> simp [observation, leak, logged]⟩
    · have leak : keyLeak q j := ⟨sk, logged⟩
      exact ⟨j, before, Or.inr (by simp [observation, leak])⟩


/-! ## The history check on the native trace -/

private abbrev NHist := native.Trace.Insts.ExamplesMerkle_authenticationHistoryPBytes rustName
private abbrev rustEq := rustName.corecmpPartialEqInst

private theorem classify_native (e : Event RustString native.Bytes) (server : RustString)
    (element : native.Bytes) :
    classify rustEq native.Bytes.Insts.CoreCmpPartialEqBytes e server element ⦃ o =>
      classify (decEq Participant) (decEq Bytes) (evAbs e) server.val (absB element) = ok o ⦄ := by
  cases e with
  | Other => simp [classify, evAbs]
  | KeyCompromised owner =>
    unfold classify
    simp only [rustEq, rustName, evAbs, decEq, bind_ok]
    by_cases h : owner = server <;> simp [h, (rust_eq owner server).not.mp, Subtype.ext_iff] <;>
      simp_all [Subtype.ext_iff]
  | ServerAuthenticated s x =>
    unfold classify
    simp only [rustEq, rustName, evAbs, decEq, bind_ok]
    by_cases h : s = server
    · simp only [h, decide_true, ↓reduceIte]
      step with bytes_eq as ⟨b, hb⟩
      by_cases hx : x = element
      · simp [(hb.mpr hx), hx]
      · have : b = false := by simpa [hx] using hb
        simp [this, absB_eq_iff, hx]
    · have hv : ¬ s.val = server.val := (rust_eq s server).not.mp h
      simp [h, hv]
  | ClientAccept s x =>
    unfold classify
    simp only [rustEq, rustName, evAbs, decEq, bind_ok]
    by_cases h : s = server
    · simp only [h, decide_true, ↓reduceIte]
      step with bytes_eq as ⟨b, hb⟩
      by_cases hx : x = element
      · simp [(hb.mpr hx), hx]
      · have : b = false := by simpa [hx] using hb
        simp [this, absB_eq_iff, hx]
    · have hv : ¬ s.val = server.val := (rust_eq s server).not.mp h
      simp [h, hv]

private def queryOf (t : native.Trace RustString) (reach : (absT t).Reachable reachability)
    (server : RustString) (element : native.Bytes) : TraceQuery :=
  ⟨⟨absT t, reach⟩, server.val, absB element⟩

private theorem obs_eq (t : native.Trace RustString) (reach : (absT t).Reachable reachability)
    (server : RustString) (element : native.Bytes) (j : Nat) (e : Event RustString native.Bytes) (o : Observation)
    (he : evAbs e = readEvent (absT t) j)
    (ho : classify (decEq Participant) (decEq Bytes) (evAbs e) server.val (absB element) = ok o) :
    o = observation (queryOf t reach server element) j := by
  have := classify_eq (queryOf t reach server element) j
  simp only [queryOf] at this
  rw [← he, ho] at this
  simp only [ok.injEq] at this
  exact this

private theorem scan_native (t : native.Trace RustString) (reach : (absT t).Reachable reachability)
    (server : RustString) (element : native.Bytes) (i : Usize) :
    check_history_loop NHist rustEq t server element i
      ⦃ res => res = true ↔ priorWitness (queryOf t reach server element) i.val ⦄ := by
  generalize hn : i.val = n
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    subst n
    unfold check_history_loop
    split
    · step as ⟨j, hj⟩
      step with event_spec as ⟨e, he⟩
      step with classify_native as ⟨o, ho⟩
      have prev : i.val = j.val + 1 := by omega
      rw [obs_eq t reach server element j.val e o he ho]
      cases h : observation (queryOf t reach server element) j.val <;> simp [prev, prior_succ, h]
      all_goals exact ih j.val (by omega) j rfl
    · have hz : i.val = 0 := by scalar_tac
      simp [priorWitness, hz]

private theorem history_native (t : native.Trace RustString) (reach : (absT t).Reachable reachability)
    (server : RustString) (element : native.Bytes) (time : Usize) :
    check_history NHist rustEq t server element time ⦃ res => res = true ⦄ := by
  unfold check_history
  step with event_spec as ⟨e, he⟩
  step with classify_native as ⟨o, ho⟩
  rw [obs_eq t reach server element time.val e o he ho]
  cases h : observation (queryOf t reach server element) time.val
  all_goals try simp
  have ha := (accept_iff _ time.val).mp h
  have witness := (prefix_witness_iff _ time.val).mpr
    (DY.Example.MerkleTree.client_authentication _ _ _ _ reach ha)
  have prior : priorWitness (queryOf t reach server element) time.val := witness
  simpa only [prior, iff_true] using scan_native t reach server element time

/-! ## Trace capacity -/

/-- The entries that `execute` writes at most for one action, as in `max_entries`. -/
private def actionEntries {P : Type} : Action P → Nat
  | .Send _ | .ProveInclusion _ _ _ | .CheckInclusion _ _ _ _ => 1
  | .Random _ | .CompromiseKey _ | .CompromiseState _ => 2
  | .GenerateKey _ => 4
  | .Authenticate _ msgs _ => msgs.val.length + 3

private theorem checked_some (x y z : Usize) (h : Usize.checked_add x y = some z) : z.val = x.val + y.val := by
  have := Usize.checked_add_bv_spec x y
  rw [h] at this
  exact this.2.1

private theorem max_entries_loop_spec {P : Type} (actions : Slice (Action P)) (total i : Usize)
    (hi : i.val ≤ actions.val.length) :
    max_entries_loop actions total i ⦃ o => ∀ n, o = some n →
      total.val + ((actions.val.drop i.val).map actionEntries).sum ≤ Usize.max ⦄ := by
  generalize hm : actions.val.length - i.val = m
  induction m generalizing total i with
  | zero =>
    unfold max_entries_loop
    have : ¬ i < Slice.len actions := by scalar_tac
    have hend : actions.val.length ≤ i.val := by omega
    simp only [this, ↓reduceIte, WP.spec_ok, Option.some.injEq]
    rintro n rfl
    simp [List.drop_eq_nil_of_le hend]; scalar_tac
  | succ m ih =>
    have lt : i.val < actions.val.length := by omega
    unfold max_entries_loop
    have : i < Slice.len actions := by scalar_tac
    simp only [this, ↓reduceIte]
    step as ⟨a, ha⟩
    rw [List.drop_eq_getElem_cons lt, List.map_cons, List.sum_cons, ← ha]
    have hrec (next : Usize) (k : Nat) (hn : next.val = total.val + k) :
        (do let i2 ← i + 1#usize; max_entries_loop actions next i2) ⦃ o => ∀ n, o = some n →
          total.val + k + ((actions.val.drop (i.val + 1)).map actionEntries).sum ≤ Usize.max ⦄ := by
      step as ⟨i2, hi2⟩
      apply WP.spec_mono (ih next i2 (by omega) (by omega))
      intro o h n e
      have := h n e
      rw [hi2, hn] at this
      omega
    cases a <;> simp only [actionEntries, lift, bind_ok]
    case Authenticate s msgs k =>
      split
      · simp
      rename_i entries he
      have hev := checked_some _ _ _ he
      try simp only
      split
      · simp
      rename_i next hn
      apply WP.spec_mono (hrec next entries.val (checked_some _ _ _ hn))
      intro o h n e
      have := h n e
      simp at hev
      omega
    all_goals
      split
      · simp
      rename_i next hn
      apply WP.spec_mono (hrec next _ (checked_some _ _ _ hn))
      intro o h n e
      have := h n e
      simp at this ⊢
      omega

private theorem trace_fits_spec {P : Type} (actions : Slice (Action P)) :
    trace_fits actions ⦃ b => b = true → (actions.val.map actionEntries).sum ≤ Usize.max ⦄ := by
  unfold trace_fits max_entries
  step with max_entries_loop_spec actions 0#usize 0#usize (by simp) as ⟨o, ho⟩
  rcases o with _ | n
  · simp
  · simpa using ho n rfl

/-! ## Execution -/

private theorem run_loop (actions : Slice (Action RustString)) (t : native.Trace RustString)
    (reach : (absT t).Reachable reachability) (i : Usize)
    (cap : t.entries.val.length + ((actions.val.drop i.val).map actionEntries).sum ≤ Usize.max) :
    execute_loop NExec actions t i ⦃ t' => (absT t').Reachable reachability ⦄ := by
  unfold execute_loop
  dsimp only
  split
  · rename_i hlt
    have lt : i.val < actions.val.length := by scalar_tac
    step as ⟨a, ha⟩
    rw [List.drop_eq_getElem_cons lt, List.map_cons, List.sum_cons, ← ha] at cap
    have next (t' : native.Trace RustString) (r' : (absT t').Reachable reachability)
        (hl : t'.entries.val.length ≤ t.entries.val.length + actionEntries a) :
        (do let i2 ← i + 1#usize; execute_loop NExec actions t' i2) ⦃ t' => (absT t').Reachable reachability ⦄ := by
      step as ⟨j, hj⟩
      exact run_loop actions t' r' j (by rw [hj]; omega)
    cases a <;> simp only [actionEntries] at cap next
    case Send r =>
      step with send_recipe_spec t r (by omega) as ⟨t', h1, h2⟩
      apply next t' _ h2
      rcases h1 with e | ⟨b, hb, e⟩
      · rw [e]; exact reach
      · rw [e]; exact runStep_reachable reach Network.reachability (absB b) hb
    case Random n =>
      step with publish_random_spec t n (by omega) as ⟨t', h1, h2⟩
      exact next t' (by rw [h1]; exact runStep_reachable reach _ _ trivial) h2
    case GenerateKey p =>
      step with generate_key_spec t p (by omega) as ⟨t', h1, h2⟩
      exact next t' (by rw [h1]; exact runStep_reachable reach _ _ trivial) h2
    case CompromiseKey k =>
      step with compromise_key_spec t k (by omega) as ⟨t', h1, h2⟩
      exact next t' (by rw [h1]; exact runStep_reachable reach _ _ trivial) h2
    case CompromiseState k =>
      step with compromise_state_spec t k (by omega) as ⟨t', h1, h2⟩
      exact next t' (by rw [h1]; exact runStep_reachable reach _ _ trivial) h2
    case Authenticate p msgs k =>
      step with authenticate_native t p (alloc.vec.Vec.deref msgs) k (by simp [alloc.vec.Vec.deref]; omega)
        as ⟨o, h1, h2⟩
      obtain ⟨_, t'⟩ := o
      try simp only [uncurry_apply_pair, bind_ok]
      simp only [alloc.vec.Vec.deref, Slice.from_val] at h2
      refine next t' ?_ (by simp only [alloc.vec.Vec.val] at h2 ⊢; omega)
      rw [h1]
      exact runStep_reachable reach Server.authenticate.reachability
        (p.val, (alloc.vec.Vec.deref msgs).val.map UScalar.val, k.val) trivial
    case ProveInclusion p h idx =>
      step with prove_inclusion_native t p h idx (by omega) as ⟨o, h1, h2⟩
      obtain ⟨_, t'⟩ := o
      try simp only [uncurry_apply_pair, bind_ok]
      refine next t' ?_ h2
      rcases h1 with e | e <;> rw [e]
      · exact reach
      · exact runStep_reachable reach Server.proveInclusion.reachability (p.val, idx.val, h.val) trivial
    case CheckInclusion p r op k =>
      step with check_inclusion_native t p r op k (by omega) as ⟨o, h1, h2⟩
      obtain ⟨_, t'⟩ := o
      try simp only [uncurry_apply_pair, bind_ok]
      refine next t' ?_ h2
      rcases h1 with e | e <;> rw [e]
      · exact reach
      · exact runStep_reachable reach Client.checkInclusion.reachability (p.val, r.val, op.val, k.val) trivial
  · simpa using reach
termination_by actions.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- The generated Rust contract for every action list, on the native instance
that `check` runs. The participant type is a Rust `String`, modelled by
`RustString`, with `rustName` for its `Clone`, `PartialEq` and `as_bytes`. -/
public theorem client_authentication.spec.proof (actions : Slice (Action RustString))
    (server : RustString) (element : native.Bytes) (time : Usize) :
    client_authentication.spec
      (World := native.Trace RustString) (Participant := RustString)
      (Clause0_Clause0_Clause0_Clause0_Clause0_Bytes := native.Bytes)
      NExec rustName.corecmpPartialEqInst actions server element time := by
  unfold client_authentication.spec client_authentication client_authentication.post execute
  intro pre
  have both := WP.spec_and pre (trace_fits_spec actions)
  obtain ⟨b, hb, hfit⟩ := WP.spec_exists both
  have fits := hfit hb
  step with empty_spec as ⟨t, ht, hl⟩
  have reach : (absT t).Reachable reachability := by rw [ht]; exact Trace.Reachable.Base
  step with run_loop actions t reach 0#usize (by simpa [hl] using fits) as ⟨t', reach'⟩
  refine WP.spec_mono (history_native t' reach' server element time) ?_
  intro res h
  simp [h, HaxProp.truth]

/-- info: 'examples.merkle_authentication.client_authentication.spec.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms client_authentication.spec.proof

end examples.merkle_authentication
