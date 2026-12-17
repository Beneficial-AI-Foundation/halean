import Challenge.Definitions.HALeanSpec.SPECS_FOR_HUMANS.Security.InputValidation

namespace HALeanProofs

/-- The schema check "must be one of these values" (probatio `In`) accepts a value exactly when HALean's model of Python equality finds it equal to one of the listed values, and passes it on unchanged; "must not be one of these values" (`NotIn`) accepts exactly when it equals none of them, also unchanged. `async_call` runs the handler on what the service's schema returns, and refuses the call with `MultipleInvalid` when the schema finds the data invalid (data outside the model, such as text outside ASCII for a check that reads text, is refused as `unsupported` instead; that case is not covered here). That a schema applies these checks to its fields, and that the equality makes `True` a member of `[1]`, is tested, not proved. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem schema_in_not_in_exact : HALeanSpec.schema_in_not_in_exact := sorry

/-- A service-call field checked against a numeric range (with at least one bound) is accepted only if it is a number within every bound that is set, inclusive or exclusive as configured, and it is then passed on unchanged. A value that is not a number is always refused with the error "invalid value or type". For whole-number bounds and a whole-number value, for a float minimum and a float value, and for a whole-number maximum and a finite float value, acceptance is exactly the comparison (a float is compared by its exact value); the same holds for a float maximum, a whole-number minimum with a float value, and a float bound with a whole-number value (finite floats in mixed comparisons), and with two bounds each is checked as if it were alone. `async_call` runs the handler on what the service's schema returns; that the schema applies this check to the field is tested, not proved. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem schema_range_enforced : HALeanSpec.schema_range_enforced := sorry

/-- The conversion to a whole number (`Coerce(int)`) gives a whole number for every value it accepts, and `async_call` runs the handler on what the service's schema returns. That the schema runs this conversion on the field is tested, not proved. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem schema_coerce_int_gives_int : HALeanSpec.schema_coerce_int_gives_int := sorry

/-- A field checked as a network port is accepted only when it reads as a whole number from 1 to 65535 (`True`, `False` and numbers with a fraction are refused), and comes out as that number: text is read by Python's `int()` grammar, and a float comes out as its exact value. `async_call` runs the handler on what the service's schema returns; that the schema applies this check to the field is tested, not proved. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem schema_port_range : HALeanSpec.schema_port_range := sorry

/-- The "make it a list" step of a service-call schema always produces a list, whatever value it is given. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem schema_ensure_list : HALeanSpec.schema_ensure_list := sorry

/-- Converting a field to a whole number gives Python's `int()` of it: a whole number is unchanged, `True` and `False` give 1 and 0, `None` and lists are refused, text is read by Python's `int()` grammar (whitespace, a sign, digits with single underscores; at most 4,300 digits), and a float is truncated toward zero (NaN and infinities are refused). Text that contains a character outside ASCII, or a vertical tab, a form feed or one of the `\x1c`-`\x1f` separators, is outside the model and is refused as unsupported; dictionaries and other values are refused. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem coerce_int_value : HALeanSpec.coerce_int_value := sorry

/-- The "make it a list" step turns `None` into the empty list, keeps a list as it is and wraps anything else in a one-element list. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem ensure_list_keeps_data : HALeanSpec.ensure_list_keeps_data := sorry

end HALeanProofs
