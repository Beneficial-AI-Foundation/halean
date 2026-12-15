/-
  Proofs of the specs about: State machine. Each one is the theorem that was proved before the
  specs existed (in the files next to this folder), typed by its spec.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.All

namespace HALeanProofs

theorem set_same_only_reports : HALeanSpec.set_same_only_reports := by
  delta HALeanSpec.set_same_only_reports; exact ⟨HALean.Core.StateMachine.set_same_only_reports_full, HALean.Core.StateMachine.asyncSet_bridge⟩

theorem set_same_state_keeps_last_changed : HALeanSpec.set_same_state_keeps_last_changed := by
  delta HALeanSpec.set_same_state_keeps_last_changed; exact ⟨HALean.Core.StateMachine.set_same_state_keeps_last_changed, HALean.Core.StateMachine.asyncSet_bridge⟩

theorem set_frame : HALeanSpec.set_frame := by
  delta HALeanSpec.set_frame; exact ⟨HALean.Core.StateMachine.set_frame, HALean.Core.StateMachine.asyncSet_bridge⟩

theorem entity_ids_set_and_removed : HALeanSpec.entity_ids_set_and_removed := by
  delta HALeanSpec.entity_ids_set_and_removed; exact ⟨⟨HALean.Core.StateMachine.set_keys, HALean.Core.StateMachine.asyncSet_bridge⟩, HALean.Core.StateMachine.remove_keys⟩

theorem domain_entity_ids_exact : HALeanSpec.domain_entity_ids_exact := by
  delta HALeanSpec.domain_entity_ids_exact; exact ⟨⟨HALean.Core.StateMachine.mem_domainEntityIds, HALean.Core.StateMachine.domainEntityIds_zip_domainStates⟩, HALean.Core.StateMachine.entry_ids, HALean.Core.StateMachine.set_order, HALean.Core.StateMachine.remove_order⟩

theorem remove_then_get_none : HALeanSpec.remove_then_get_none := by
  delta HALeanSpec.remove_then_get_none; exact HALean.Core.StateMachine.remove_then_get_none

theorem reserve_then_unavailable : HALeanSpec.reserve_then_unavailable := by
  delta HALeanSpec.reserve_then_unavailable; exact HALean.Core.StateMachine.reserve_then_unavailable

theorem asyncSet_bridge : HALeanSpec.asyncSet_bridge := by
  delta HALeanSpec.asyncSet_bridge; exact HALean.Core.StateMachine.asyncSet_bridge

theorem set_then_get : HALeanSpec.set_then_get := by
  delta HALeanSpec.set_then_get; exact HALean.Core.StateMachine.set_then_get

theorem force_changes : HALeanSpec.force_changes := by
  delta HALeanSpec.force_changes; exact HALean.Core.StateMachine.force_changes

theorem set_fires_its_event : HALeanSpec.set_fires_its_event := by
  delta HALeanSpec.set_fires_its_event; exact HALean.Core.StateMachine.set_fires_its_event

theorem remove_succeeds : HALeanSpec.remove_succeeds := by
  delta HALeanSpec.remove_succeeds; exact HALean.Core.StateMachine.remove_succeeds

theorem reserve_available_exact : HALeanSpec.reserve_available_exact := by
  delta HALeanSpec.reserve_available_exact; exact HALean.Core.StateMachine.reserve_available_exact

end HALeanProofs
