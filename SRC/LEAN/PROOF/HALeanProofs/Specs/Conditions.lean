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
  delta HALeanSpec.condition_and_false_exact; exact ⟨HALean.Automation.evalAnd_false_iff, HALean.Automation.evalAnd_ne_none,
    fun _ _ => rfl⟩

theorem condition_or_exact : HALeanSpec.condition_or_exact := by
  delta HALeanSpec.condition_or_exact
  exact ⟨⟨HALean.Automation.evalOr_true_iff, HALean.Automation.evalOr_false_iff, HALean.Automation.evalOr_ne_none⟩,
    fun env cs => (HALean.Automation.condition_dispatch env cs).2.1⟩

theorem condition_not_is_negated_or : HALeanSpec.condition_not_is_negated_or := by
  delta HALeanSpec.condition_not_is_negated_or
  exact ⟨HALean.Automation.evalNot_eq_negate_evalOr, fun env cs => (HALean.Automation.condition_dispatch env cs).2.2,
    fun env cs => (HALean.Automation.condition_dispatch env cs).2.1⟩

theorem condition_dispatch : HALeanSpec.condition_dispatch := by
  delta HALeanSpec.condition_dispatch; exact HALean.Automation.condition_dispatch

theorem condition_edge_cases : HALeanSpec.condition_edge_cases := by
  delta HALeanSpec.condition_edge_cases; exact ⟨HALean.Automation.evalAnd_nil, HALean.Automation.evalOr_nil, HALean.Automation.evalCond_disabled, HALean.Automation.evalNot_disabled, HALean.Automation.evalAnd_all_disabled,
    fun env pre c post h => HALean.Automation.evalNot_skip_none env c post h pre []⟩

theorem automation_conditions_exact : HALeanSpec.automation_conditions_exact := by
  delta HALeanSpec.automation_conditions_exact
  refine ⟨HALean.Automation.checkAutomationConditions_iff, ?_, ?_⟩
  · intro ai tv e acc a runVars vars ha hown hv hc
    exact HALean.Automation.triggerAutomation_conditions ai tv e acc a vars ha runVars hown hv hc
  · intro ai tv e acc a runVars vars ha hown hv hc hr
    exact HALean.Automation.triggerAutomation_start ai tv e acc a vars ha runVars hown hv hc hr

theorem script_conditions_exact : HALeanSpec.script_conditions_exact := by
  delta HALeanSpec.script_conditions_exact
  exact ⟨⟨⟨HALean.Automation.testConditions_true_iff, HALean.Automation.testConditions_false_iff⟩,
    fun ctx r cs th el as c rest h => HALean.Automation.step_if_exact ctx r cs th el as c rest h,
    fun ctx r opts dflt as c rest h => HALean.Automation.step_choose_exact ctx r opts dflt as c rest h,
    fun ctx r i cs body c ov rest h hc => HALean.Automation.step_while_exit ctx r i cs body c ov rest h hc,
    fun ctx r i cs body c ov rest h hi hc => HALean.Automation.step_until_exit ctx r i cs body c ov rest h hi hc⟩,
    HALean.Automation.step_if_coe, HALean.Automation.step_choose_coe⟩

theorem timeBound_refuses_nonstring : HALeanSpec.timeBound_refuses_nonstring := by
  delta HALeanSpec.timeBound_refuses_nonstring
  exact ⟨fun j k v hf hs => HALean.Automation.timeBound?_nonstring j k v hf hs,
    HALean.Automation.timeBound?_none_iff, HALean.Automation.timeBound?_fixed_iff⟩

theorem continue_on_error_cv_boolean : HALeanSpec.continue_on_error_cv_boolean := by
  delta HALeanSpec.continue_on_error_cv_boolean
  exact ⟨HALean.Automation.cvBoolField_iff, HALean.Automation.cvBoolean_table⟩

end HALeanProofs
