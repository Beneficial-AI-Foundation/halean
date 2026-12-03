/-
  Primary specs: Stability / RunModes.
  Statements only; the proofs are in `HALeanProofs` (theorem of the same name
  without `_spec`).
-/
import HALean.Automation.Engine

open Lean

namespace HALean.Automation

/-- PRIMARY SPEC For an automation set to "restart" mode, a new trigger is never turned away, whatever the limit on runs and however many runs are already going. -/
def restart_never_rejects_spec : Prop :=
  ∀ (m n : Nat) (why : String),
    admit .restart m n ≠ .reject why

/-- PRIMARY SPEC For an automation set to "single" mode (one run at a time), a new trigger starts a run exactly when none of that automation's runs is going; if one is going, the new run does not start. -/
def single_exclusive_spec : Prop :=
  ∀ (m n : Nat),
    (admit .single m n = .start) ↔ n = 0

/-- PRIMARY SPEC In every mode except "restart", given a limit of at least one run and no more runs going than that limit: whenever a new trigger is accepted (started or put in the queue), fewer runs than the limit were going, so accepting it cannot take the number of runs over the limit. -/
def admit_bounded_spec : Prop :=
  ∀ (mode : Mode) (m n : Nat) (hm : 1 ≤ m) (hn : n ≤ m) (hmode : mode ≠ .restart) (hadm : admit mode m n = .start ∨ admit mode m n = .enqueue),
    n + 1 ≤ m

/-- PRIMARY SPEC For an automation set to "queued" mode, if some run is going and the limit on runs has not been reached, a new trigger waits in the queue instead of starting alongside the running one. -/
def queued_waits_spec : Prop :=
  ∀ (m n : Nat) (h0 : n ≠ 0) (hm : n ≠ m),
    admit .queued m n = .enqueue

end HALean.Automation
