/-
  Proofs of the specs about: Triggers. Each one is the theorem that was proved before the
  specs existed (in the files next to this folder), typed by its spec.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.All

namespace HALeanProofs

theorem state_match_from_to : HALeanSpec.state_match_from_to := by
  delta HALeanSpec.state_match_from_to
  exact ⟨⟨HALean.Automation.match_invert, HALean.Automation.match_all⟩,
    HALean.Automation.stateMatch_values, HALean.Automation.processStateMatch_arr,
    HALean.Automation.stateMatch_pos, HALean.Automation.stateMatch_neg,
    HALean.Automation.stateMatch_none, HALean.Automation.onStateTrigger_no_match,
    HALean.Automation.onStateTrigger_match_all⟩

end HALeanProofs
