# Stability

HALean does not crash, hang or grow without limit.

## Proved here (PRIMARY specs)

### Run limits (`RunLimits.lean`)

- `runs_bounded`: Starting from the engine with no script entities (the engine of `halean-automation`; an engine with script entities, as in `halean-script`, is not covered), after any sequence of state changes, events, clock ticks, service results and reloads of the automations, an automation set to `single` or `restart` mode never has more than one run going, and one set to `queued` or `parallel` mode never has more runs than its `max` setting. This is proved in two ways: from an `init` whose automations all have a `max` of at least 1 (any later `init` too), and for the lines `halean-automation` reads (`processLine`), where the configuration decoder refuses a `max` below 2, as Home Assistant does, so no condition on `max` is needed: every automation the decoder accepts has a limit of at least 2, and that limit is the configured `max` read as a whole number, or 10 when no `max` is given. A run counts while it is running or waiting in the queue; branches inside a `parallel` action are not counted. The statement is about HALean's hand-written Lean model of the engine; its agreement with Home Assistant is by reading and tests only.
- `finished_run_removed`: When a top-level run of an automation finishes, for any reason (done, stopped, aborted, failed condition or error), it is no longer in the list of live runs when the engine is done finishing it: answering a waiting caller, releasing the queue and starting the next queued run do not bring it back, so a finished run never counts against `max` again. This is stated for an engine without script entities whose run ids were all handed out by the engine, and it assumes that the engine's limit on nested handler calls is at least 1 (it is 10,000; the proofs treat it as an unknown number).
- `admit_bounded`: For an automation whose `max` is at least 1 and which has at most `max` runs, whenever the run-mode decision starts or queues one more run, the number of runs stays within `max` (in `restart` mode the decision starts a run only when none is running). (This is about the single admission decision; the engine-wide bound is `runs_bounded`.)

## Not proved (open obligations)

- **`restart` leads to a new run.** That a trigger of a `restart` automation schedules exactly one new start (`restartRun_starts`) is not proved (it needs an induction over the engine's handlers), so `restart_never_rejects` covers only the admission decision and the `triggerAutomation` bridge.
- **Decoders.** The condition and action decoders (`decodeCondition`, `decodeAction`) are `partial`, so `timeBound_refuses_nonstring` and `continue_on_error_cv_boolean` are about the readers they call, and the `max` bound of `halean-script` is open.
- **Run limits with scripts.** `runs_bounded` covers engines started from automations alone (its proof keeps the invariant "no script entities"). With script entities (`halean-script`, the bridge's `--scripts`), a `restart` start briefly has two runs (as in Home Assistant), so the invariant does not hold at every point and the bound is not proved.
- **Every step finishes without running out of budget.** Every step returns, because the engine is written as total functions, but some loops are cut off by a fuel budget (`ENGINE_FUEL`, `LOOP_FUEL`, `STEP_FUEL`); that the budget is never reached when `repeat` loops are bounded is not proved. The same holds for template rendering and for draining the event queue.
- **Crashes in the executables.** The proofs are about the Lean functions; the JSON line front ends (`CODE/Exe/`) and the Python bridge are not covered.
