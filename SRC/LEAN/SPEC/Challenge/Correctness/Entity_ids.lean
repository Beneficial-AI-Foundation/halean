import Challenge.Definitions.HALeanSpec.SPECS_FOR_HUMANS.Correctness.EntityIds

namespace HALeanProofs

/-- A domain (such as `light`) passes HALean's `valid_domain` check exactly when it matches Home Assistant's pattern with `\d` read as the ASCII digits: non-empty, made of lower-case letters a-z, digits 0-9 and underscores, not starting or ending with an underscore, with no double underscore after the first character; one final line break is allowed, as in Python. Python's `\d` also matches other Unicode digits, which Home Assistant accepts and HALean refuses. The pattern is written out in Lean (`DomainRe`); that it is Home Assistant's pattern is checked by reading and tests, not proved. -/
theorem validDomain_iff : HALeanSpec.validDomain_iff := sorry

/-- HALean's `splitEntityId` gives the domain and the object id exactly when the id is the domain, a dot and the object id, the domain contains no dot, and neither part is empty. That this is what Home Assistant's `split_entity_id` does is checked by reading and tests, not proved. -/
theorem splitEntityId_some : HALeanSpec.splitEntityId_some := sorry

/-- An entity id is read with Home Assistant's `cv.entity_id` (HALean's `cvEntityIdStr`): it is accepted exactly when it is ASCII and its lower-cased form is a valid entity id; the accepted value is that lower-cased form. (Which configuration keys are read this way is tested, not proved, because the condition and action decoders are `partial` functions: the `entity_id` and `zone` keys of triggers and conditions, an action's own `entity_id` (read as `cv.comp_entity_ids` reads it, which also accepts `all` and `none`), and, through `entity_bounds_checked`, the entity ids given as thresholds and time bounds. An entity id given as text in a service action's `target` is checked when the configuration is loaded, as `cv.comp_entity_ids_or_uuids` checks it (which also accepts `all`, `none` and entity registry ids), and is sent in lower case; a templated target is checked and lower-cased when the call is made.) -/
theorem cvEntityIdStr_iff : HALeanSpec.cvEntityIdStr_iff := sorry

/-- An entity id given as a threshold (`above` or `below` of a `numeric_state`) or as a time bound (`before` or `after` of a time condition) is read as Home Assistant's `cv.entity_domain` reads it: the text must hold exactly one id (no comma) which, with surrounding spaces, tabs and line breaks removed, passes `cv.entity_id`, so it is ASCII text and is lower-cased, and whose domain is one of the allowed ones (`input_number`, `number`, `sensor` or `zone` for a threshold; `input_datetime`, `time` or `sensor` for a time bound); the bound is that lower-cased id. Home Assistant also strips other white space, such as a no-break space; HALean refuses such an id. A threshold counts as absent only when its key is absent: an explicit `null` is refused. A disabled `numeric_state` condition's thresholds are not read. (Tested, not proved: that the decoders call these readers, that a condition with no threshold or no time key is refused, and the same check on a time trigger's `at`.) -/
theorem entity_bounds_checked : HALeanSpec.entity_bounds_checked := sorry

end HALeanProofs
