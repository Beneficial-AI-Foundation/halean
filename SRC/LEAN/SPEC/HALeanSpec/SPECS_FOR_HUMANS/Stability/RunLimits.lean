/-
  Run limits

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

-- Review 2: the `halean-script` conjunct (the same bound for an engine started with script
-- entities, the bridge's `--scripts`) is not stated because it is not proved.
/--PRIMARY SPEC
Starting from the engine with no script entities (the engine of `halean-automation`; an engine
with script entities, as in `halean-script`, is not covered), after any sequence of state changes,
events, clock ticks, service results and reloads of the automations, an automation set to `single`
or `restart` mode never has more than one run going, and one set to `queued` or `parallel` mode
never has more runs than its `max` setting. This is proved in two ways: from an `init` whose
automations all have a `max` of at least 1 (any later `init` too), and for the lines
`halean-automation` reads (`processLine`), where the configuration decoder refuses a `max` below 2,
as Home Assistant does, so no condition on `max` is needed. A run counts while it is running or
waiting in the queue; branches inside a `parallel` action are not counted. The statement is about
HALean's hand-written Lean model of the engine; its agreement with Home Assistant is by reading
and tests only.
-/
def _root_.HALeanSpec.runs_bounded : Prop :=
  (∀ (autos : List Automation) (sts : List EntityState) (now : Instant) (loc : Option Sun.Observer) (hmax : ∀ a ∈ autos, 1 ≤ a.maxRuns) (is : List Input) (hi : ∀ i ∈ is, i.ok) (ai : Nat) (a : Automation),
    let e := is.foldl (fun e i => (e.step i).1) (Engine.step {} (.init autos sts now loc)).1
    e.automations[ai]? = some a →
    ((a.mode = .single ∨ a.mode = .restart) → (runsOf e ai).length ≤ 1) ∧
    ((a.mode = .queued ∨ a.mode = .parallel) → (runsOf e ai).length ≤ a.maxRuns))
  ∧ (∀ (lines : List String) (ai : Nat) (a : Automation),
    let e := lines.foldl (fun e l => (processLine e l).1) (default : Engine)
    e.automations[ai]? = some a →
    ((a.mode = .single ∨ a.mode = .restart) → (runsOf e ai).length ≤ 1) ∧
    ((a.mode = .queued ∨ a.mode = .parallel) → (runsOf e ai).length ≤ a.maxRuns))

end HALean.Automation

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
For an automation whose `max` is at least 1 and which has at most `max` runs, whenever the run-mode
decision starts or queues one more run, the number of runs stays within `max` (in `restart` mode
the decision starts a run only when none is running). (This is about the single admission
decision; the engine-wide bound is `runs_bounded`.)
-/
def _root_.HALeanSpec.admit_bounded : Prop :=
  ∀ (mode : Mode) (m n : Nat) (hm : 1 ≤ m) (hn : n ≤ m) (hadm : admit mode m n = .start ∨ admit mode m n = .enqueue),
    n + 1 ≤ m

end HALean.Automation
