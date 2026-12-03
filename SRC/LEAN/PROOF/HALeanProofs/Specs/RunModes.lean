/-
  Proofs of the specs about: Run modes. Each one is the theorem that was proved before the
  specs existed (in the files next to this folder), typed by its spec.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.All

namespace HALeanProofs

theorem single_exclusive : HALeanSpec.single_exclusive := by
  delta HALeanSpec.single_exclusive; exact HALean.Automation.single_exclusive

theorem restart_never_rejects : HALeanSpec.restart_never_rejects := by
  delta HALeanSpec.restart_never_rejects; exact HALean.Automation.restart_never_rejects

theorem queued_waits : HALeanSpec.queued_waits := by
  delta HALeanSpec.queued_waits; exact HALean.Automation.queued_waits

end HALeanProofs
