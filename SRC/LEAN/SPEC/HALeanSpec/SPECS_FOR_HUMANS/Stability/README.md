# Stability

HALean does not crash, hang or grow without limit.

## Proved here (PRIMARY specs)

### Run limits (`RunLimits.lean`)

- `runs_bounded`: Whatever happens (any sequence of state changes, events, clock ticks, service results and reloads of the automations), an automation set to `single` or `restart` mode never has more than one run going, and one set to `queued` or `parallel` mode never has more runs than its `max` setting, provided every automation loaded has a `max` of at least 1. A run counts while it is running or waiting in the queue; branches inside a `parallel` action are not counted.
- `admit_bounded`: For an automation that is not in `restart` mode, whose `max` is at least 1 and which has at most `max` runs, whenever the run-mode decision starts or queues one more run, the number of runs stays within `max`. (This is about the single admission decision; the engine-wide bound is `runs_bounded`.)
- `engine_inv_steps`: If the engine has no script entities and every automation has `max` at least 1 and is within its run limit, this stays true after any sequence of inputs in which every `init` gives each automation a `max` of at least 1.
- `engine_inv_step`: The run-limit invariant (no script entities; every automation has `max` at least 1 and is within its run limit) is kept by any single input, as long as an `init` input gives each automation a `max` of at least 1.
- `engine_handlers_keep_inv`: Every run handler of the engine (drive a run, finish a run, release the queue, finish a parallel branch, answer a service call, continue, stop or cancel a run, start or call a script) keeps the run-limit invariant, at every nesting depth.
- `engine_admission_keeps_inv`: When the engine admits a new top-level run of an automation and the run-mode decision neither rejects it nor asks for a restart, adding that run keeps the run-limit invariant.
- `engine_restart_keeps_inv`: Restarting an automation (stopping its older runs, then admitting the new one) keeps the run-limit invariant.


## Not proved (open obligations)

- **Run limits with scripts.** `runs_bounded` assumes no script entities. With scripts, a `restart` start briefly has two runs (as in Home Assistant), so the invariant does not hold at every point and the bound is not proved.
- **Every step finishes without running out of budget.** Every step returns, because the engine is written as total functions, but some loops are cut off by a fuel budget (`ENGINE_FUEL`, `LOOP_FUEL`, `STEP_FUEL`); that the budget is never reached when `repeat` loops are bounded is not proved. The same holds for template rendering and for draining the event queue.
- **Crashes in the executables.** The proofs are about the Lean functions; the JSON line front ends (`CODE/Exe/`) and the Python bridge are not covered.
