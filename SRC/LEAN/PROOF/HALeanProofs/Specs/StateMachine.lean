/-
  Proofs of the specs about: State machine. Each one is the theorem that was proved before the
  specs existed (in the files next to this folder), typed by its spec.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.All

namespace HALeanProofs

theorem set_same_only_reports : HALeanSpec.set_same_only_reports := by
  delta HALeanSpec.set_same_only_reports; exact HALean.Core.StateMachine.set_same_only_reports

theorem set_same_state_keeps_last_changed : HALeanSpec.set_same_state_keeps_last_changed := by
  delta HALeanSpec.set_same_state_keeps_last_changed; exact HALean.Core.StateMachine.set_same_state_keeps_last_changed

theorem set_frame : HALeanSpec.set_frame := by
  delta HALeanSpec.set_frame; exact HALean.Core.StateMachine.set_frame

theorem entity_ids_set_and_removed : HALeanSpec.entity_ids_set_and_removed := by
  delta HALeanSpec.entity_ids_set_and_removed; exact ⟨HALean.Core.StateMachine.set_keys, HALean.Core.StateMachine.remove_keys⟩

theorem domain_entity_ids_exact : HALeanSpec.domain_entity_ids_exact := by
  delta HALeanSpec.domain_entity_ids_exact; exact ⟨HALean.Core.StateMachine.mem_domainEntityIds, HALean.Core.StateMachine.domainEntityIds_zip_domainStates⟩

theorem remove_then_get_none : HALeanSpec.remove_then_get_none := by
  delta HALeanSpec.remove_then_get_none; exact HALean.Core.StateMachine.remove_then_get_none

theorem reserve_then_unavailable : HALeanSpec.reserve_then_unavailable := by
  delta HALeanSpec.reserve_then_unavailable; exact HALean.Core.StateMachine.reserve_then_unavailable

end HALeanProofs
