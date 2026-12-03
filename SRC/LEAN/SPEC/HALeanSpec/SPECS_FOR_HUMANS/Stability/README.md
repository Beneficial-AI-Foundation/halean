# Stability

HALean does not crash, hang or grow without limit.

## Proved here (PRIMARY specs)

### Run limits (`RunLimits.lean`)

- `runs_bounded`: Whatever happens (any sequence of state changes, events, clock ticks, service results and reloads of the automations), an automation set to `single` or `restart` mode never has more than one run going, and one set to `queued` or `parallel` mode never has more runs than its `max` setting, provided every automation loaded has a `max` of at least 1. A run counts while it is running or waiting in the queue; branches inside a `parallel` action are not counted.
- `admit_bounded`: For an automation that is not in `restart` mode, whose `max` is at least 1 and which has at most `max` runs, whenever the run-mode decision starts or queues one more run, the number of runs stays within `max`. (This is about the single admission decision; the engine-wide bound is `runs_bounded`.)


Helper specs used by the proofs above (SECONDARY, in `SECONDARY_SPECS/`): `engine_inv_steps`, `engine_inv_step`, `engine_handlers_keep_inv`, `engine_admission_keeps_inv`, `engine_restart_keeps_inv`.


## Not proved (open obligations)

- **Run limits with scripts.** `runs_bounded` covers engines started from automations alone (its proof keeps the invariant "no script entities"). With script entities (`halean-script`, the bridge's `--scripts`), a `restart` start briefly has two runs (as in Home Assistant), so the invariant does not hold at every point and the bound is not proved.
- **Every step finishes without running out of budget.** Every step returns, because the engine is written as total functions, but some loops are cut off by a fuel budget (`ENGINE_FUEL`, `LOOP_FUEL`, `STEP_FUEL`); that the budget is never reached when `repeat` loops are bounded is not proved. The same holds for template rendering and for draining the event queue.
- **Crashes in the executables.** The proofs are about the Lean functions; the JSON line front ends (`CODE/Exe/`) and the Python bridge are not covered.
