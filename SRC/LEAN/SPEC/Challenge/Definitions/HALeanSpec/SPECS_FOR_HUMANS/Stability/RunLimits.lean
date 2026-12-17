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
Starting from the engine with no script entities (the engine of `halean-automation`; an engine with
script entities, as in `halean-script`, is not covered), after any sequence of state changes,
events, clock ticks, service results and reloads of the automations, an automation set to `single`
or `restart` mode never has more than one run going, and one set to `queued` or `parallel` mode
never has more runs than its `max` setting. This is proved in two ways: from an `init` whose
automations all have a `max` of at least 1 (any later `init` too), and for the lines
`halean-automation` reads (`processLine`), where the configuration decoder refuses a `max` below 2,
as Home Assistant does, so no condition on `max` is needed: every automation the decoder accepts has
the mode its `mode` setting names (`single` when none is given; any other value is refused) and has
a limit of at least 2, and that limit is the configured `max` read as a whole number, or 10 when no
`max` is given (a JSON number is read through `Value.ofJson`, a `partial` function, so that this
reading matches Python's `int()` is tested, not proved). A run counts while it is running or waiting in the queue; branches inside a
`parallel` action are not counted. The statement is about HALean's hand-written Lean model of the
engine; its agreement with Home Assistant is by reading and tests only.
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
  ∧ (∀ (j : Lean.Json) (n : Nat) (eid : Option String) (x : Automation),
    decodeAutomation j n eid = .ok x → 2 ≤ x.maxRuns)
  ∧ (∀ (j : Lean.Json) (n : Nat) (eid : Option String) (x : Automation),
    decodeAutomation j n eid = .ok x →
    (field? j "max" = none → x.maxRuns = 10) ∧
    (∀ v, field? j "max" = some v →
      ∃ i : Int, pyIntOfJson? v = some i ∧ 2 ≤ i ∧ x.maxRuns = i.toNat))
  -- the decoded mode is the configured one (`single` when the key is absent)
  ∧ (∀ (j : Lean.Json) (n : Nat) (eid : Option String) (x : Automation),
    decodeAutomation j n eid = .ok x → HALeanSpec.ModeOf (field? j "mode") = some x.mode)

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
  (∀ (mode : Mode) (m n : Nat) (hm : 1 ≤ m) (hn : n ≤ m) (hadm : admit mode m n = .start ∨ admit mode m n = .enqueue),
    n + 1 ≤ m)
  ∧ (∀ (m n : Nat), admit .restart m n = .start → n = 0)

end HALean.Automation

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
When the engine's finishing step is applied to a top-level run of an automation, with whatever
outcome it is given, the run is no longer in the list of live runs when that step is done:
answering a waiting caller and releasing the queue (which wakes the next queued run; it starts after
this one is finished) do not bring it back. What later steps do with the list is not part of this
statement. Runs stopped from outside (a `restart`, turning the automation off, a reload) are removed by the
stop step, which this row does not cover. This is stated for an engine without
script entities whose run ids were all handed out by the engine, and it assumes that the engine's
limit on nested handler calls is at least 1 (it is 10,000; the proofs treat it as an unknown
number).
-/
def _root_.HALeanSpec.finished_run_removed : Prop :=
  1 ≤ ENGINE_FUEL →
  ∀ (e : Engine) (acc : List Cmd) (r : Run) (end_ : RunEnd),
    e.scripts = [] → (∀ x ∈ e.runs, x.id < e.nextRunId) → r ∈ e.runs → r.parent = none →
    ∀ x ∈ (((finishRun r end_).run (e, acc)).2.1).runs, x.id ≠ r.id

end HALean.Automation
