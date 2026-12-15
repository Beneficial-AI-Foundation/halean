/-
  Proofs of the specs about: Service registry. Each one is the theorem that was proved before the
  specs existed (in the files next to this folder), typed by its spec.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.All

namespace HALeanProofs

theorem has_after_register : HALeanSpec.has_after_register := by
  delta HALeanSpec.has_after_register; exact HALean.Core.has_after_register

theorem service_removed : HALeanSpec.service_removed := by
  delta HALeanSpec.service_removed; exact ⟨HALean.Core.has_after_remove, HALean.Core.call_after_remove_not_found⟩

theorem service_return_response_rules : HALeanSpec.service_return_response_rules := by
  delta HALeanSpec.service_return_response_rules; exact ⟨HALean.Core.call_return_response_needs_blocking, HALean.Core.call_none_return_response_errors, HALean.Core.call_only_needs_return_response⟩

theorem registry_names_lowercase : HALeanSpec.registry_names_lowercase := by
  delta HALeanSpec.registry_names_lowercase; exact ⟨HALean.Core.wf_register, HALean.Core.wf_remove⟩

theorem call_valid_reaches_handler : HALeanSpec.call_valid_reaches_handler := by
  delta HALeanSpec.call_valid_reaches_handler; exact HALean.Core.call_valid_reaches_handler

theorem registry_frame : HALeanSpec.registry_frame := by
  delta HALeanSpec.registry_frame; exact HALean.Core.registry_frame

theorem asyncCall_validates : HALeanSpec.asyncCall_validates := by
  delta HALeanSpec.asyncCall_validates; exact HALean.Core.asyncCall_validates

theorem hass_call_refused : HALeanSpec.hass_call_refused := by
  delta HALeanSpec.hass_call_refused; exact ⟨HALean.Core.Hass.step_call_prepare_error, HALean.Core.Hass.callService_prepare_error⟩

end HALeanProofs
