import Challenge.Definitions.HALeanSpec.SPECS_FOR_HUMANS.Correctness.Helpers

namespace HALeanProofs

/-- For an on/off helper (`input_boolean`): toggling twice gives back the same helper, and toggling always changes its state; turning it on (or off) twice is the same as once, and afterwards its state is `on` (or `off`). -/
theorem input_boolean_services : HALeanSpec.input_boolean_services := sorry

/-- For a number helper (`input_number`): after a successful `set_value`, `increment` or `decrement`, the value is not below the minimum and not above the maximum, and the settings are unchanged. A `set_value` below the minimum or above the maximum is refused with an `Invalid` error. (A value that is not a number, NaN, is neither below nor above, as in Home Assistant.) -/
theorem input_number_stays_in_range : HALeanSpec.input_number_stays_in_range := sorry

/-- For a selection helper (`input_select`): after a successful `select_option`, `select_first`/`select_last` or `select_next`/`select_previous`, the current option is one of the options, which are unchanged. After a successful `set_options` with a non-empty list, the current option is one of the new options. -/
theorem input_select_keeps_valid_option : HALeanSpec.input_select_keeps_valid_option := sorry

/-- A selection helper created from settings with at least one option, and an initial option (if any) among them, starts with its current option among the options, whether or not a previous state is restored. Whenever the current option is among the options, the helper's state is that option, never `unknown`. -/
theorem input_select_create_valid : HALeanSpec.input_select_create_valid := sorry

/-- For a counter helper whose minimum is not above its maximum: `increment`, `decrement` and `reset` leave the value within the bounds that are set. A successful `set_value` (whatever the bounds) stores exactly the requested value, which is within the bounds, and leaves the settings unchanged. (A new counter may start outside its bounds, as in Home Assistant.) -/
theorem counter_stays_in_bounds : HALeanSpec.counter_stays_in_bounds := sorry

/-- Cancelling or finishing a timer leaves it idle, with nothing scheduled, no remaining time and no end time, set back to its configured duration, and its callback is never due. -/
theorem timer_idle_after_cancel : HALeanSpec.timer_idle_after_cancel := sorry

end HALeanProofs
