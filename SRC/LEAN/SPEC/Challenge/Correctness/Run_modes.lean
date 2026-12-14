import Challenge.Definitions.HALeanSpec.SPECS_FOR_HUMANS.Correctness.RunModes

namespace HALeanProofs

/-- An automation in `single` mode starts a new run exactly when none of its runs is in progress. -/
theorem single_exclusive : HALeanSpec.single_exclusive := sorry

/-- An automation in `restart` mode never refuses a trigger. -/
theorem restart_never_rejects : HALeanSpec.restart_never_rejects := sorry

/-- An automation in `queued` mode that has runs in progress, but not exactly `max` of them, puts a new trigger in the queue instead of running it at the same time. -/
theorem queued_waits : HALeanSpec.queued_waits := sorry

end HALeanProofs
