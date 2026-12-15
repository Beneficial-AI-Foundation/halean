import Challenge.Definitions.HALeanSpec.SPECS_FOR_HUMANS.Correctness.RunModes

namespace HALeanProofs

/-- When it is triggered and its variables and conditions pass, an automation in `single` mode starts a new run exactly when none of its runs is in progress; otherwise the trigger is refused ("Already running"), and a trigger that arrives while the automation has a run changes nothing in the engine. When the automation is triggered and its variables and conditions pass, the engine does what the run-mode decision says (`TriggerAdmission`): it refuses with a warning, starts the run at once or queues it, and hands a `restart` decision (which a `single` automation never gets) to the restart step, whose outcome is not proved. -/
theorem single_exclusive : HALeanSpec.single_exclusive := sorry

/-- An automation in `restart` mode never refuses a trigger, and with no run in progress the decision is to start one at once. When the automation is triggered and its variables and conditions pass, the engine does what the run-mode decision says (`TriggerAdmission`). (That a restart trigger then leads to a new run is not proved.) -/
theorem restart_never_rejects : HALeanSpec.restart_never_rejects := sorry

/-- An automation in `queued` mode that has runs in progress, but not exactly `max` of them, puts a new trigger in the queue instead of running it at the same time: when it is triggered and its variables and conditions pass, the engine adds the new run at the end of its runs, waiting, and does not start it. -/
theorem queued_waits : HALeanSpec.queued_waits := sorry

/-- When an automation is triggered and its variables and conditions pass, the run mode decides: with no run in progress the new run starts at once; otherwise `single` refuses ("Already running"), `restart` decides to stop the running ones and start the new one, and `queued` and `parallel` refuse when exactly `max` runs exist ("Maximum number of runs exceeded"), else `queued` puts the new run at the end of the queue without starting it and `parallel` starts it at once. (For `restart` this is the decision only: that the engine then stops the running ones and the new run starts is not proved; a further trigger can stop the replacement before it starts, as in Home Assistant.) -/
theorem admit_exact : HALeanSpec.admit_exact := sorry

end HALeanProofs
