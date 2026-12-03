/-
  First theorems about the translated engine.
-/
import HALean.Automation.Engine
import HALeanProofs.Template.Proofs
import SPECS_FOR_HUMANS.Stability.RunModes
import SPECS_FOR_HUMANS.Correctness.Templates
import SPECS_FOR_HUMANS.Correctness.StateTriggers
open Lean

namespace HALean.Automation

/-! ### Conditions -/

/-- An empty `and` is true (`AndConditionChecker` with no conditions). -/
theorem evalAnd_nil (env : CondEnv) : evalCond env (.and []) = .ok (some true) := by
  simp [evalCond, evalAnd]

/-- An empty `or` is false. -/
theorem evalOr_nil (env : CondEnv) : evalCond env (.or []) = .ok (some false) := by
  simp [evalCond, evalOr]

/-- A disabled condition returns `None` … -/
theorem evalCond_disabled (env : CondEnv) : evalCond env .disabled = .ok none := by
  simp [evalCond]

/-- … which `not` treats as falsy, so `not [disabled]` is true. -/
theorem evalNot_disabled (env : CondEnv) :
    evalCond env (.not [.disabled]) = .ok (some true) := by
  simp [evalCond, evalNot]

/-- … and `and` skips, so disabling every condition of an `and` makes it true. -/
theorem evalAnd_all_disabled (env : CondEnv) (n : Nat) :
    evalAnd env (List.replicate n .disabled) [] = .ok (some true) := by
  induction n with
  | zero => simp [evalAnd]
  | succ n ih => simp [List.replicate_succ, evalAnd, evalCond, ih]

/-- An automation with no conditions always passes its condition check. -/
theorem checkAutomationConditions_nil (env : CondEnv) :
    checkAutomationConditions env [] = true := by
  simp [checkAutomationConditions, evalAnd]

/-- `_test_conditions` on an empty list is `True`. -/
theorem testConditions_nil (env : CondEnv) : testConditions env [] = some true := rfl

/-! ### State matching (`process_state_match`) -/

/-- `not_to: X` matches exactly what `to: X` does not. -/
theorem match_invert : match_invert_spec := fun vs v => by
  simp [StateMatch.matches]

/-- With neither from/to given, every value matches. -/
theorem match_all : match_all_spec := fun v => by
  simp [StateMatch.matches]

/-! ### Run modes (`Script.async_run`) -/

/-- `single`: a second run is admitted only when nothing is running. -/
theorem single_exclusive : single_exclusive_spec := fun m n => by
  unfold HALean.Automation.admit; by_cases h : n = 0 <;> simp [h]

/-- `restart` never rejects a trigger. -/
theorem restart_never_rejects : restart_never_rejects_spec := fun m n why => by
  unfold HALean.Automation.admit; by_cases h : n = 0 <;> simp [h]

/-- `queued`/`parallel`: admitting never takes the number of runs above `max`
(given the invariant `n ≤ max` and `max ≥ 1`, which config validation ensures). -/
theorem admit_bounded : admit_bounded_spec := fun mode m n hm hn hmode hadm => by
  unfold HALean.Automation.admit at hadm
  by_cases h0 : n = 0
  · omega
  · by_cases hs : mode = .single
    · subst hs; simp [h0] at hadm
    · by_cases hmax : n = m
      · subst hmax; simp [h0, hs, hmode] at hadm
      · omega

/-- A `queued` script with work in flight always queues (never runs in parallel). -/
theorem queued_waits : queued_waits_spec := fun m n h0 hm => by
  unfold HALean.Automation.admit; simp [h0, hm]

end HALean.Automation

/-! ### Template conditions -/

namespace HALean.Automation

/-- A template condition whose template is static (e.g. `value_template: "true"`)
is decided by its text alone, case-insensitively, as `condition.async_template`
does. -/
theorem templateCond_static : templateCond_static_spec := fun env t h => by
  simp [templateCond, Template.render_static t _ h]

end HALean.Automation
