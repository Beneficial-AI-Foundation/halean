/-
  Run limits (secondary specs: used by the proofs of other specs)

  How many runs of an automation can be live at once, over every sequence of inputs.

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

namespace HALean.Automation
open Lean

/--SECONDARY SPEC
If the engine has no script entities and every automation has `max` at least 1 and is within its
run limit, this stays true after any sequence of inputs in which every `init` gives each
automation a `max` of at least 1.
-/
def _root_.HALeanSpec.engine_inv_steps : Prop :=
  ∀ {e : Engine} (he : Inv e) (is : List Input) (hi : ∀ i ∈ is, i.ok),
    Inv (is.foldl (fun e i => (e.step i).1) e)

end HALean.Automation

namespace HALean.Automation
open Lean

/--SECONDARY SPEC
The run-limit invariant (no script entities; every automation has `max` at least 1 and is within
its run limit) is kept by any single input, as long as an `init` input gives each automation a
`max` of at least 1.
-/
def _root_.HALeanSpec.engine_inv_step : Prop :=
  ∀ {e : Engine} (he : Inv e) (i : Input) (hi : i.ok),
    Inv (e.step i).1

end HALean.Automation

namespace HALean.Automation
open Lean

/--SECONDARY SPEC
Every run handler of the engine (drive a run, finish a run, release the queue, finish a parallel
branch, answer a service call, continue, stop or cancel a run, start or call a script) keeps the
run-limit invariant, at every nesting depth.
-/
def _root_.HALeanSpec.engine_handlers_keep_inv : Prop :=
  HPres engine

end HALean.Automation

namespace HALean.Automation
open Lean

/--SECONDARY SPEC
When the engine admits a new top-level run of an automation and the run-mode decision neither
rejects it nor asks for a restart, adding that run keeps the run-limit invariant.
-/
def _root_.HALeanSpec.engine_admission_keeps_inv : Prop :=
  ∀ {e : Engine} {ai : Nat} {a : Automation} (h : Inv e) (ha : e.automations[ai]? = some a) (hd : ∀ why, admit a.mode a.maxRuns (runsOf e ai).length = .reject why → False) (hnr : ¬(admit a.mode a.maxRuns (runsOf e ai).length == .restart) = true) (run : Run) {e' : Engine} (hr : e'.runs = e.runs ++ [run]) (hrai : run.autoIdx = ai) (hrp : run.parent = none) (ha' : e'.automations = e.automations) (hs' : e'.scripts = e.scripts),
    Inv e'

end HALean.Automation

namespace HALean.Automation
open Lean

/--SECONDARY SPEC
Restarting an automation (stopping its older runs, then admitting the new one) keeps the run-limit
invariant.
-/
def _root_.HALeanSpec.engine_restart_keeps_inv : Prop :=
  ∀ (ai : Nat) (tv : TriggerVars) (vs : List (String × Template.Value)) (existing : List Run),
    Pres (restartRun ai tv vs existing)

end HALean.Automation
