/-
  Proofs of the specs about: Triggers. Each one is the theorem that was proved before the
  specs existed (in the files next to this folder), typed by its spec.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.All

namespace HALeanProofs

theorem state_match_from_to : HALeanSpec.state_match_from_to := by
  delta HALeanSpec.state_match_from_to; exact ⟨HALean.Automation.match_invert, HALean.Automation.match_all⟩

end HALeanProofs
