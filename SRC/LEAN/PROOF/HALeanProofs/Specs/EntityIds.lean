/-
  Proofs of the specs about: Entity ids. Each one is the theorem that was proved before the
  specs existed (in the files next to this folder), typed by its spec.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.All

namespace HALeanProofs

theorem validEntityId_iff : HALeanSpec.validEntityId_iff := by
  delta HALeanSpec.validEntityId_iff; exact HALean.Core.validEntityId_iff

theorem validDomain_iff : HALeanSpec.validDomain_iff := by
  delta HALeanSpec.validDomain_iff; exact HALean.Core.validDomain_iff

theorem splitEntityId_some : HALeanSpec.splitEntityId_some := by
  delta HALeanSpec.splitEntityId_some; exact HALean.Core.splitEntityId_some

theorem cvEntityIdStr_iff : HALeanSpec.cvEntityIdStr_iff := by
  delta HALeanSpec.cvEntityIdStr_iff; exact HALean.Automation.cvEntityIdStr_iff

theorem entity_bounds_checked : HALeanSpec.entity_bounds_checked := by
  delta HALeanSpec.entity_bounds_checked; exact HALean.Automation.entity_bounds_checked

end HALeanProofs
