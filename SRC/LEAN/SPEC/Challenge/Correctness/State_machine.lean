import Challenge.Definitions.HALeanSpec.SPECS_FOR_HUMANS.Correctness.StateMachine

namespace HALeanProofs

/-- Setting an entity to the state and attributes it already has (without forcing an update) changes nothing except its "last reported" time, and the only event fired is `state_reported`. "The attributes it already has" means attributes that HALean's model of Python equality (`attrsEq`, built on a `partial` function) finds equal; that identical attributes always compare equal is tested, not proved. A write given no context also uses up a fresh context id. This is stated on `async_set_internal`; `hass.states.async_set` reaches it with the lower-cased id and `attributes or {}`. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem set_same_only_reports : HALeanSpec.set_same_only_reports := sorry

/-- Successfully setting the state of one entity stores that entity and leaves every other entity unchanged. Through `async_set` the entity is stored under its lower-case id. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem set_frame : HALeanSpec.set_frame := sorry

/-- After successfully setting an entity, the known entity ids are the previous ones plus that id (in lower case). After successfully removing an entity, they are the previous ones minus that id (in lower case). The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem entity_ids_set_and_removed : HALeanSpec.entity_ids_set_and_removed := sorry

/-- The list of entity ids of a domain contains exactly the stored entities of that domain, in the order they were added, each paired with its stored state. Setting a new entity adds its (lower-case) id at the end, setting an existing one keeps its place, and removing one deletes it in place; for an ASCII domain, `async_entity_ids(domain)` and `async_all(domain)` give these lists for the lower-cased domain. (Non-ASCII domains are outside the model, which refuses them as unsupported.) The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem domain_entity_ids_exact : HALeanSpec.domain_entity_ids_exact := sorry

/-- After an entity (given in lower case) is successfully removed, looking it up finds nothing. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem remove_then_get_none : HALeanSpec.remove_then_get_none := sorry

/-- After an entity id (lower-case ASCII) is successfully reserved, it is reported as not available. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem reserve_then_unavailable : HALeanSpec.reserve_then_unavailable := sorry

/-- After a successful `async_set` of a lower-case id, `get` returns a state whose value is the text of the given state (HALean's `pyStr`, its model of Python's `str()`, which is tested, not proved, to match Python; for some floats it prints more digits than Python does, for example 2⁻²⁴) and whose attributes are the given ones (`attributes or {}`), unless the old attributes were kept because HALean's model of Python equality (`attrsEq`, built on a `partial` function) finds them equal. (This assumes the stored attributes are dicts, which holds in every machine built from the empty one by `async_set`, `async_remove` and `async_reserve`.) The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem set_then_get : HALeanSpec.set_then_get := sorry

/-- `async_remove` succeeds on every ASCII entity id, whether or not the entity exists. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem remove_succeeds : HALeanSpec.remove_succeeds := sorry

/-- Setting an entity to the state it already has, without forcing an update (`force_update`), never moves its "last changed" time, whatever happens to its attributes. This holds for `async_set`, which looks the entity up by its lower-case id. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem set_same_state_keeps_last_changed : HALeanSpec.set_same_state_keeps_last_changed := sorry

/-- A forced `async_set` (`force_update`) is always a change: it fires exactly one event, `state_changed`, and the stored state's last-changed and last-updated times are the time of the write. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem force_changes : HALeanSpec.force_changes := sorry

/-- A successful `async_set` fires exactly one event, at the write's time, with the given context (or the next fresh one). It is `state_reported` only for an unforced write of the state the entity already has; otherwise it is `state_changed`, carrying the old state and the state now stored under the lower-case id. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem set_fires_its_event : HALeanSpec.set_fires_its_event := sorry

/-- For a lower-case ASCII id, `async_available` is true exactly when the id is neither stored nor reserved; reserving succeeds exactly when it is available, and changes no stored state. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem reserve_available_exact : HALeanSpec.reserve_available_exact := sorry

end HALeanProofs
