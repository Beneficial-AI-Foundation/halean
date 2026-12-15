/-
  Proofs of the specs about: Run limits. Each one is the theorem that was proved before the
  specs existed (in the files next to this folder), typed by its spec.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.All

namespace HALeanProofs

theorem runs_bounded : HALeanSpec.runs_bounded := by
  delta HALeanSpec.runs_bounded; exact ⟨HALean.Automation.runs_bounded, HALean.Automation.runs_bounded_lines,
    HALean.Automation.decodeAutomation_max, HALean.Automation.decodeAutomation_maxRuns,
    HALean.Automation.decodeAutomation_mode⟩

theorem admit_bounded : HALeanSpec.admit_bounded := by
  delta HALeanSpec.admit_bounded; exact ⟨HALean.Automation.admit_bounded_all, HALean.Automation.admit_restart_start⟩

theorem engine_inv_steps : HALeanSpec.engine_inv_steps := by
  delta HALeanSpec.engine_inv_steps; exact HALean.Automation.Inv.steps

theorem engine_inv_step : HALeanSpec.engine_inv_step := by
  delta HALeanSpec.engine_inv_step; exact HALean.Automation.Inv.step

theorem engine_handlers_keep_inv : HALeanSpec.engine_handlers_keep_inv := by
  delta HALeanSpec.engine_handlers_keep_inv; exact HALean.Automation.HPres.engine

theorem engine_admission_keeps_inv : HALeanSpec.engine_admission_keeps_inv := by
  delta HALeanSpec.engine_admission_keeps_inv; exact HALean.Automation.Inv.admitted

theorem engine_restart_keeps_inv : HALeanSpec.engine_restart_keeps_inv := by
  delta HALeanSpec.engine_restart_keeps_inv; exact HALean.Automation.Pres.restartRun

theorem finished_run_removed : HALeanSpec.finished_run_removed := by
  delta HALeanSpec.finished_run_removed; exact HALean.Automation.finished_run_removed

end HALeanProofs
