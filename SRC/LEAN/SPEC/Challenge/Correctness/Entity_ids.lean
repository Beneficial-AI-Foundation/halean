import Challenge.Definitions.HALeanSpec.SPECS_FOR_HUMANS.Correctness.EntityIds

namespace HALeanProofs

/-- An entity id (such as `light.kitchen`) is accepted exactly when it matches Home Assistant's pattern: a domain and an object id separated by a dot, each made of lower-case letters a-z, digits 0-9 and underscores, not starting or ending with an underscore, with no double underscore after the first character; one final line break is allowed, as in Python. -/
theorem validEntityId_iff : HALeanSpec.validEntityId_iff := sorry

/-- A domain (such as `light`) is accepted exactly when it matches Home Assistant's pattern: lower-case letters a-z, digits 0-9 and underscores, not starting or ending with an underscore, with no double underscore after the first character; one final line break is allowed, as in Python. -/
theorem validDomain_iff : HALeanSpec.validDomain_iff := sorry

/-- Splitting an entity id gives the domain and the object id exactly when the id is the domain, a dot and the object id, the domain contains no dot, and neither part is empty. -/
theorem splitEntityId_some : HALeanSpec.splitEntityId_some := sorry

end HALeanProofs
