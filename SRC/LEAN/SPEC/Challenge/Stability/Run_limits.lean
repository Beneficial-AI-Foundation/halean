import Challenge.Definitions.HALeanSpec.SPECS_FOR_HUMANS.Stability.RunLimits

namespace HALeanProofs

/-- Whatever happens (any sequence of state changes, events, clock ticks, service results and reloads of the automations), an automation set to `single` or `restart` mode never has more than one run going, and one set to `queued` or `parallel` mode never has more runs than its `max` setting, provided every automation loaded has a `max` of at least 1. A run counts while it is running or waiting in the queue; branches inside a `parallel` action are not counted. -/
theorem runs_bounded : HALeanSpec.runs_bounded := sorry

/-- For an automation that is not in `restart` mode, whose `max` is at least 1 and which has at most `max` runs, whenever the run-mode decision starts or queues one more run, the number of runs stays within `max`. (This is about the single admission decision; the engine-wide bound is `runs_bounded`.) -/
theorem admit_bounded : HALeanSpec.admit_bounded := sorry

end HALeanProofs
