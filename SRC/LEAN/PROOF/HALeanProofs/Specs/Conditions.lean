/-
  Proofs of the specs about: Conditions. Each one is the theorem that was proved before the
  specs existed (in the files next to this folder), typed by its spec.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.All

namespace HALeanProofs

theorem condition_and_true_exact : HALeanSpec.condition_and_true_exact := by
  delta HALeanSpec.condition_and_true_exact; exact HALean.Automation.evalAnd_true_iff

theorem condition_and_false_exact : HALeanSpec.condition_and_false_exact := by
  delta HALeanSpec.condition_and_false_exact; exact ⟨HALean.Automation.evalAnd_false_iff, HALean.Automation.evalAnd_ne_none⟩

theorem condition_or_exact : HALeanSpec.condition_or_exact := by
  delta HALeanSpec.condition_or_exact; exact ⟨HALean.Automation.evalOr_true_iff, HALean.Automation.evalOr_false_iff, HALean.Automation.evalOr_ne_none⟩

theorem condition_not_is_negated_or : HALeanSpec.condition_not_is_negated_or := by
  delta HALeanSpec.condition_not_is_negated_or; exact HALean.Automation.evalNot_eq_negate_evalOr

theorem condition_edge_cases : HALeanSpec.condition_edge_cases := by
  delta HALeanSpec.condition_edge_cases; exact ⟨HALean.Automation.evalAnd_nil, HALean.Automation.evalOr_nil, HALean.Automation.evalCond_disabled, HALean.Automation.evalNot_disabled, HALean.Automation.evalAnd_all_disabled⟩

theorem automation_conditions_exact : HALeanSpec.automation_conditions_exact := by
  delta HALeanSpec.automation_conditions_exact; exact HALean.Automation.checkAutomationConditions_iff

theorem script_conditions_exact : HALeanSpec.script_conditions_exact := by
  delta HALeanSpec.script_conditions_exact; exact ⟨HALean.Automation.testConditions_true_iff, HALean.Automation.testConditions_false_iff⟩

end HALeanProofs
