import Challenge.Definitions.HALeanSpec.SPECS_FOR_HUMANS.Correctness.StateMachine

namespace HALeanProofs

/-- Setting an entity to the state and attributes it already has (without forcing an update) changes nothing except its "last reported" time, and the only event fired is `state_reported`. -/
theorem set_same_only_reports : HALeanSpec.set_same_only_reports := sorry

/-- Setting an entity to the state it already has never moves its "last changed" time, whatever happens to its attributes. -/
theorem set_same_state_keeps_last_changed : HALeanSpec.set_same_state_keeps_last_changed := sorry

/-- Successfully setting the state of one entity stores that entity and leaves every other entity unchanged. -/
theorem set_frame : HALeanSpec.set_frame := sorry

/-- After successfully setting an entity, the known entity ids are the previous ones plus that id. After successfully removing an entity, they are the previous ones minus that id (in lower case). -/
theorem entity_ids_set_and_removed : HALeanSpec.entity_ids_set_and_removed := sorry

/-- The list of entity ids of a domain contains exactly the stored entities of that domain, in the order they were added, each paired with its stored state. -/
theorem domain_entity_ids_exact : HALeanSpec.domain_entity_ids_exact := sorry

/-- After an entity (given in lower case) is successfully removed, looking it up finds nothing. -/
theorem remove_then_get_none : HALeanSpec.remove_then_get_none := sorry

/-- After an entity id (lower-case ASCII) is successfully reserved, it is reported as not available. -/
theorem reserve_then_unavailable : HALeanSpec.reserve_then_unavailable := sorry

end HALeanProofs
