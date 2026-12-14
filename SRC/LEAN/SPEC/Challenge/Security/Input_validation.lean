import Challenge.Definitions.HALeanSpec.SPECS_FOR_HUMANS.Security.InputValidation

namespace HALeanProofs

/-- A service-call field checked with "must be one of these values" is accepted exactly when its value equals one of the listed values (using Python's equality, so `True` counts as a member of `[1]`), and it is passed on unchanged. A field checked with "must not be one of these values" is accepted exactly when it equals none of them, and is also passed on unchanged. -/
theorem schema_in_not_in_exact : HALeanSpec.schema_in_not_in_exact := sorry

/-- A service-call field checked against a numeric range (with at least one bound) is accepted only if it is a number within every bound that is set, inclusive or exclusive as configured, and it is then passed on unchanged. A value that is not a number is always refused with the error "invalid value or type". -/
theorem schema_range_enforced : HALeanSpec.schema_range_enforced := sorry

/-- When a service-call field must be converted to a whole number, every value it accepts comes out as a whole number. -/
theorem schema_coerce_int_gives_int : HALeanSpec.schema_coerce_int_gives_int := sorry

/-- A field checked as a network port is accepted only as a whole number from 1 to 65535. -/
theorem schema_port_range : HALeanSpec.schema_port_range := sorry

/-- The "make it a list" step of a service-call schema always produces a list, whatever value it is given. -/
theorem schema_ensure_list : HALeanSpec.schema_ensure_list := sorry

end HALeanProofs
