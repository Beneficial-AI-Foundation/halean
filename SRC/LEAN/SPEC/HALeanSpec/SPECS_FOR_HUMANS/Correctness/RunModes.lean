/-
  Run modes

  The decision `single`, `restart`, `queued` and `parallel` make when an automation is triggered
  again.

  Each spec is stated in the namespace of the code it is about, so names read as in the code.
-/
import CODE.HALean
import SPEC.HALeanSpec.Definitions.Conditions
import SPEC.HALeanSpec.Definitions.Engine
import SPEC.HALeanSpec.Definitions.EntityIds
import SPEC.HALeanSpec.Definitions.EventBus
import SPEC.HALeanSpec.Definitions.Hass
import SPEC.HALeanSpec.Definitions.Helpers
import SPEC.HALeanSpec.Definitions.ServiceRegistry
import SPEC.HALeanSpec.Definitions.Text
import SPEC.HALeanSpec.SECONDARY_SPECS.RunLimits

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
When it is triggered and its variables and conditions pass, an automation in `single` mode starts a
new run exactly when none of its runs is in progress; otherwise the trigger is refused ("Already
running"), and a trigger that arrives while the automation has a run changes nothing in the engine.
When the automation is triggered and its variables and conditions pass, the engine does what the
run-mode decision says (`TriggerAdmission`): it refuses with a warning, starts the run at once or
queues it, and hands a `restart` decision (which a `single` automation never gets) to the restart
step, whose outcome is not proved.
-/
def _root_.HALeanSpec.single_exclusive : Prop :=
  (∀ (m n : Nat), (admit .single m n = .start) ↔ n = 0)
  ∧ (∀ (m n : Nat), n ≠ 0 → admit .single m n = .reject "Already running")
  ∧ HALeanSpec.TriggerAdmission
  ∧ (∀ (ai : Nat) (tv : TriggerVars) (e : Engine) (acc : List Cmd) (a : Automation),
      e.automations[ai]? = some a → a.mode = .single → runsOf e ai ≠ [] →
      ((triggerAutomation ai tv).run (e, acc)).2.1 = e)

end HALean.Automation

namespace HALean.Automation
open Lean

-- Review 2: partly applied. The conjunct that `restartRun` schedules exactly one new start
-- (`restartRun_starts`, needs an induction over `handlers`) is not proved, so it is not stated;
-- "a restart trigger leads to a new run" is therefore not yet covered.
/--PRIMARY SPEC
An automation in `restart` mode never refuses a trigger, and with no run in progress the decision
is to start one at once. When the automation is triggered and its variables and conditions pass,
the engine does what the run-mode decision says (`TriggerAdmission`). (That a restart trigger then
leads to a new run is not proved.)
-/
def _root_.HALeanSpec.restart_never_rejects : Prop :=
  (∀ (m n : Nat) (why : String), admit .restart m n ≠ .reject why)
  ∧ (∀ (m : Nat), admit .restart m 0 = .start)
  ∧ HALeanSpec.TriggerAdmission

end HALean.Automation

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
An automation in `queued` mode that has runs in progress, but not exactly `max` of them, puts a
new trigger in the queue instead of running it at the same time: when it is triggered and its
variables and conditions pass, the engine adds the new run at the end of its runs, waiting, and
does not start it.
-/
def _root_.HALeanSpec.queued_waits : Prop :=
  (∀ (m n : Nat), n ≠ 0 → n ≠ m → admit .queued m n = .enqueue)
  ∧ HALeanSpec.TriggerAdmission

end HALean.Automation

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
When an automation is triggered and its variables and conditions pass, the run mode decides: with no
run in progress the new run starts at once; otherwise `single` refuses ("Already running"),
`restart` decides to stop the running ones and start the new one, and `queued` and `parallel` refuse
when exactly `max` runs exist ("Maximum number of runs exceeded"), else `queued` puts the new run at
the end of the queue without starting it and `parallel` starts it at once. (This is the decision
only. That the engine, on a `restart` decision, then stops the running ones and the new run starts
is not proved; a further trigger can stop the replacement before it starts, as in Home Assistant.)
-/
def _root_.HALeanSpec.admit_exact : Prop :=
  (∀ (mode : Mode) (m n : Nat), admit mode m n = HALeanSpec.admitTable mode m n)
  ∧ HALeanSpec.TriggerAdmission

end HALean.Automation
