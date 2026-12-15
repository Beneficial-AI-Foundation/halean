import Challenge.Definitions.HALeanSpec.SPECS_FOR_HUMANS.Correctness.Triggers

namespace HALeanProofs

/-- In a state trigger, `not_to` (or `not_from`) with a list of states matches exactly the states that `to` (or `from`) with the same list does not match, and a state match with no list given (no `to`, `from`, `not_to` or `not_from`) matches every state. `to` (or `from`) with a list matches exactly the states equal, under Python's `==`, to one of its members. In the configuration, a trigger in which `to` and `not_to` (or `from` and `not_from`) are both present, even as `null`, is refused, as in Home Assistant; otherwise `to`/`from` given means that list is used, else `not_to`/`not_from` given means its list inverted, else every state matches; a change whose old or new state does not match is ignored by the trigger, and a trigger with none of `to`, `from`, `not_to` and `not_from`, and with no `attribute` or `for`, fires on every change of its entities, attribute-only changes included (a trigger with only `not_to: ["on"]` does not: it is the complement of its list). (Python's `==` here is HALean's `pyJsonEq`, a `partial` function, and which keys the trigger decoder passes to this reading is not proved.) -/
theorem state_match_from_to : HALeanSpec.state_match_from_to := sorry

end HALeanProofs
