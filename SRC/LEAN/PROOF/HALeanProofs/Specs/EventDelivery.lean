/-
  Proofs of the specs about: Event delivery. Each one is the theorem that was proved before the
  specs existed (in the files next to this folder), typed by its spec.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.All

namespace HALeanProofs

theorem hass_quiet_while_dispatching : HALeanSpec.hass_quiet_while_dispatching := by
  delta HALeanSpec.hass_quiet_while_dispatching; exact HALean.Core.Hass.quiet

theorem runListener_deliveries : HALeanSpec.runListener_deliveries := by
  delta HALeanSpec.runListener_deliveries; exact HALean.Core.Hass.runListener_deliveries

theorem runJob_deliveries : HALeanSpec.runJob_deliveries := by
  delta HALeanSpec.runJob_deliveries; exact HALean.Core.Hass.runJob_deliveries

theorem dispatchLoop_deliveries : HALeanSpec.dispatchLoop_deliveries := by
  delta HALeanSpec.dispatchLoop_deliveries; exact HALean.Core.Hass.dispatchLoop_deliveries

theorem fireInternal_first : HALeanSpec.fireInternal_first := by
  delta HALeanSpec.fireInternal_first; exact HALean.Core.Hass.fireInternal_first

theorem set_delivers_first : HALeanSpec.set_delivers_first := by
  delta HALeanSpec.set_delivers_first; exact ⟨fun n env h eid st attrs force c sm ev hd hs hu => HALean.Core.Hass.set_delivers_first_any n env h eid st attrs force c sm ev hd hs hu, HALean.Core.Hass.step_set⟩

end HALeanProofs
