import Challenge.Definitions.HALeanSpec.SPECS_FOR_HUMANS.Correctness.Conditions

namespace HALeanProofs

/-- A `not` condition gives exactly the opposite of an `or` of the same conditions (an error stays an error). The condition checker evaluates every `not` condition and every `or` condition this way, over that condition's own list of conditions. -/
theorem condition_not_is_negated_or : HALeanSpec.condition_not_is_negated_or := sorry

/-- An empty `and` is true and an empty `or` is false. A disabled condition gives "no result" (Home Assistant's `None`), which `not` treats as false, so `not` of a disabled condition is true, while an `and` of only disabled conditions is true. A "no result" anywhere in a `not`'s list is skipped: the `not` gives the same answer as without it. -/
theorem condition_edge_cases : HALeanSpec.condition_edge_cases := sorry

/-- A script's list of conditions passes exactly when none of them is false or fails, and it comes out false exactly when some condition is false and all the conditions before it passed. The conditions of a script's `if`, `choose`, `repeat while` and `repeat until` pass exactly when that is so: `if` takes its `then` branch only when its list passes (else its `else` branch, or nothing), `choose` takes the first option whose list passes (else its default, or nothing), a `while` loop ends as soon as its list does not pass, and an `until` loop ends as soon as its list does not come out false. -/
theorem script_conditions_exact : HALeanSpec.script_conditions_exact := sorry

/-- In a time condition, a `before` or `after` value that is not text is refused when the automation's time bounds are read, as Home Assistant's schema refuses it; it is never treated as absent (an unquoted `after: 22:00:00`, which YAML reads as the number 79200, is an error, not "no bound"). An absent `before` or `after` is no bound, and only an absent one; and a text bound that `parse_time` reads as a time of day is that time (the reader gives a fixed time exactly for such a text; `parse_time` is the model of `parseTimeSeconds_iff`). (That the condition decoder calls this reader is not proved: the decoder is a `partial` function.) -/
theorem timeBound_refuses_nonstring : HALeanSpec.timeBound_refuses_nonstring := sorry

/-- An action's `continue_on_error` (and a `stop` action's `error`) is read as Home Assistant's `cv.boolean` reads it: absent is off, true, a non-zero number or a yes word turns it on, false, zero or a no word leaves it off, and any other value is refused. The yes and no words are those that `cvBooleanText_iff` lists: text is read by `cvBooleanText`, the reader of that row. (That the action decoder calls this reader is not proved: the decoder is a `partial` function. The configuration's JSON value is turned into a template value by `Value.ofJson`, also a `partial` function: that a JSON boolean or string arrives unchanged, and a JSON number as the same number up to floating-point rounding (so `1e-400` arrives as 0, as Python reads it), is tested, not proved.) -/
theorem continue_on_error_cv_boolean : HALeanSpec.continue_on_error_cv_boolean := sorry

/-- An `and` condition is false exactly when one of its conditions is false (even if another one failed), and it never comes out as "disabled". The condition checker evaluates every `and` condition this way, over that condition's own list of conditions. -/
theorem condition_and_false_exact : HALeanSpec.condition_and_false_exact := sorry

/-- An `or` condition (given the errors collected so far) is true exactly when one of its conditions is true; it is false exactly when no error was collected and none of its conditions is true or fails; it never comes out as "disabled". The condition checker evaluates every `or` condition this way, over that condition's own list of conditions. -/
theorem condition_or_exact : HALeanSpec.condition_or_exact := sorry

/-- An automation's conditions pass exactly when none of them is false and none of them fails with an error. When the automation is triggered and its variables render, a failing condition list stops the trigger without changing the engine (only a debug log line is written), and a passing one lets the run-mode decision start the run. -/
theorem automation_conditions_exact : HALeanSpec.automation_conditions_exact := sorry

end HALeanProofs
