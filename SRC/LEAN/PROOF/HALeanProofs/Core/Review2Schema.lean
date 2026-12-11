/-
  Second spec review: the schema checks, exactly (integer range, ports), and the schema runner
  of `async_call`.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.Core.ProbatioProofs
import PROOF.HALeanProofs.Core.ProbatioSpec
import PROOF.HALeanProofs.Core.ServiceRegistrySpec

namespace HALean.Core
open HALean.Template

theorem checkRange_int_iff (a b : Option Int) (minIncl maxIncl : Bool) (x : Int) (w : Value)
    (hb : a.isSome ∨ b.isSome) :
    checkRange (a.map .int) (b.map .int) minIncl maxIncl (.int x) = .ok w ↔
      (w = .int x ∧ (∀ a', a = some a' → if minIncl then a' ≤ x else a' < x) ∧
                    (∀ b', b = some b' → if maxIncl then x ≤ b' else x < b')) := by
  have hn : ((a.map Value.int).isNone && (b.map Value.int).isNone) = false := by
    cases a <;> cases b <;> simp_all
  unfold checkRange
  simp only [hn, Bool.false_eq_true, ite_false, Value.num?]
  have hr : rangeOk (a.map .int) (b.map .int) minIncl maxIncl (.i x) = true ↔
      ((∀ a', a = some a' → if minIncl then a' ≤ x else a' < x) ∧
       (∀ b', b = some b' → if maxIncl then x ≤ b' else x < b')) := by
    cases a <;> cases b <;> cases minIncl <;> cases maxIncl <;>
      simp [rangeOk, Value.num?, minOk, maxOk, numGe, numLt, numEq] <;> omega
  by_cases h : rangeOk (a.map .int) (b.map .int) minIncl maxIncl (.i x) = true
  · simp only [h, ite_true, pure, Except.pure, Except.ok.injEq]
    have := hr.mp h
    constructor
    · rintro rfl; exact ⟨rfl, this⟩
    · rintro ⟨rfl, _⟩; rfl
  · simp only [h, ite_false]
    constructor
    · intro h'; cases h'
    · rintro ⟨_, h2⟩
      exact absurd (hr.mpr h2) h


theorem checkPort_exact (v w : Value) (h : checkPort v = .ok w) :
    ∃ i, w = .int i ∧ 1 ≤ i ∧ i ≤ 65535 ∧ pyInt? v = .ok (some i) ∧ (∀ b, v ≠ .bool b) ∧
      (∀ f, v = .float f → (f.floor == f) = true) := by
  unfold checkPort at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · rename_i f
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · rename_i hf
      split at h
      · rename_i i hfi
        split at h
        · simp [pure, Except.pure] at h
          rename_i hi
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
          refine ⟨i, h.symm, hi.1, hi.2, by simp [pyInt?, hfi, pure, Except.pure], by intros; simp, ?_⟩
          intro f' hff
          cases hff
          simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hf
          have h2 := hf.2
          unfold bne at h2
          simpa using h2
        · simp [throw, throwThe, MonadExceptOf.throw] at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
  · rename_i hb hf
    simp only [bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i r0 hp
      split at h
      · rename_i i hi
        split at h
        · simp [pure, Except.pure] at h
          rename_i hi2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hi2
          exact ⟨hi, h.symm, hi2.1, hi2.2, hp, fun b e => hb b e, fun f' e => absurd e (hf f')⟩
        · simp [throw, throwThe, MonadExceptOf.throw] at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h


theorem asyncCall_validates : HALeanSpec.asyncCall_validates := by
  intro r a now d s svc sch hf hrc hsch
  constructor
  · intro processed hv
    simp [Registry.asyncCall, Registry.prepareCall, hf, hrc, hsch, hv]
  · intro errs hv
    simp [Registry.asyncCall, Registry.prepareCall, hf, hrc, hsch, hv]


theorem coerce_int_value : (HALeanSpec.coerce_int_value) := by
  refine ⟨fun i => rfl, fun b => rfl, ?_, fun xs w => ?_, ?_⟩
  · intro w h
    have : checkCoerce .int .none = .error (inv "expected int") := rfl
    rw [this] at h; cases h
  · intro h
    have : checkCoerce .int (.list xs) = .error (inv "expected int") := rfl
    rw [this] at h; cases h
  · intro v w h
    unfold checkCoerce at h
    simp only [bind, Except.bind] at h
    cases hp : pyInt? v with
    | error e => simp [hp] at h
    | ok r =>
      cases r with
      | none => simp [hp, throw, throwThe, MonadExceptOf.throw] at h
      | some i =>
        simp only [hp, pure, Except.pure, Except.ok.injEq] at h
        exact ⟨i, h.symm, rfl⟩

theorem ensure_list_keeps_data : (HALeanSpec.ensure_list_keeps_data) := by
  refine ⟨rfl, fun xs => rfl, ?_⟩
  intro v hv
  cases v <;> first | rfl | exact absurd hv (by simp)

end HALean.Core
