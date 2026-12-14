import Challenge.Definitions.HALeanSpec.SPECS_FOR_HUMANS.Correctness.Conditions

namespace HALeanProofs

/-- An `or` condition (given the errors collected so far) is true exactly when one of its conditions is true; it is false exactly when no error was collected and none of its conditions is true or fails; it never comes out as "disabled". -/
theorem condition_or_exact : HALeanSpec.condition_or_exact := sorry

/-- A `not` condition gives exactly the opposite of an `or` of the same conditions (an error stays an error). -/
theorem condition_not_is_negated_or : HALeanSpec.condition_not_is_negated_or := sorry

/-- An empty `and` is true and an empty `or` is false. A disabled condition gives "no result" (Home Assistant's `None`), which `not` treats as false, so `not` of a disabled condition is true, while an `and` of only disabled conditions is true. -/
theorem condition_edge_cases : HALeanSpec.condition_edge_cases := sorry

/-- An automation's conditions pass exactly when none of them is false and none of them fails with an error. -/
theorem automation_conditions_exact : HALeanSpec.automation_conditions_exact := sorry

/-- A script's list of conditions passes exactly when none of them is false or fails, and it comes out false exactly when some condition is false and all the conditions before it passed. -/
theorem script_conditions_exact : HALeanSpec.script_conditions_exact := sorry

end HALeanProofs
