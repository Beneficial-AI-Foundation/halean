# Security

Untrusted input cannot make HALean do something it should not.

## Proved here (PRIMARY specs)

### Input validation (`InputValidation.lean`)

- `schema_in_not_in_exact`: A service-call field checked with "must be one of these values" is accepted exactly when its value equals one of the listed values (using Python's equality, so `True` counts as a member of `[1]`), and it is passed on unchanged. A field checked with "must not be one of these values" is accepted exactly when it equals none of them, and is also passed on unchanged.
- `schema_range_enforced`: A service-call field checked against a numeric range (with at least one bound) is accepted only if it is a number within every bound that is set, inclusive or exclusive as configured, and it is then passed on unchanged. A value that is not a number is always refused with the error "invalid value or type".
- `schema_coerce_int_gives_int`: When a service-call field must be converted to a whole number, every value it accepts comes out as a whole number.
- `schema_port_range`: A field checked as a network port is accepted only when it reads as a whole number from 1 to 65535 (`True`, `False` and numbers with a fraction are refused), and comes out as that number.
- `schema_ensure_list`: The "make it a list" step of a service-call schema always produces a list, whatever value it is given.
- `coerce_int_value`: Converting a field to a whole number gives Python's `int()` of it: a whole number is unchanged, `True` and `False` give 1 and 0, and `None` and lists are refused; every value it accepts comes out as `int()` of the input.
- `ensure_list_keeps_data`: The "make it a list" step turns `None` into the empty list, keeps a list as it is and wraps anything else in a one-element list.

## Not proved (open obligations)

- **One-field schema bridges and Python equality.** `schema_in_not_in_exact`, `schema_range_enforced`, `schema_coerce_int_gives_int` and `schema_port_range` are proved for the leaf checks and, through `asyncCall_validates`, for how `async_call` runs a handler on what the schema returns. That a whole one-field schema gives exactly the leaf check's result, and that `pyEq` is Python's `==` on scalars (so `True` is a member of `[1]`), are open: `Validator.run`, `runMapping` and `pyEq` are `partial`.
- **Whole service schemas.** Only the leaf validators are proved. The schema runner (`Validator.run` in `CODE/HALean/Core/Schema.lean`) is a `partial def`, so nothing is proved about whole schemas (for example that a schema accepts its own output). Reason: it has to be made total first (structural recursion over the nested validator).
- **The engine only does what the automations say.** There is no theorem that every service call the engine asks for comes from an action of a configured automation or script. Reason: not stated yet; the engine is a pure function (`Engine.step`), which makes it statable.
- **Nobody can connect to the app from outside.** Not a theorem. The engine executables only read JSON lines on standard input and write them on standard output; the network connection to Home Assistant is made by the Python bridge (`SRC/bridge/bridge.py`), which is not verified.
