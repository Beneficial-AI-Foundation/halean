/-
  The automation engine: the run-count invariant.

  Definitions used only to state specs (moved here from the proof files, with
  their names and namespaces unchanged, so the proofs and the specs share them).
-/
import CODE.HALean.Automation.Engine

namespace HALean.Automation
open Lean

/-- How many live runs an automation may have. -/
def cap (a : Automation) : Nat :=
  match a.mode with
  | .single | .restart => 1
  | .queued | .parallel => a.maxRuns

end HALean.Automation

namespace HALean.Automation
open Lean

/-- Every automation has `max ≥ 1` and at most `cap` live runs. -/
def Bounded (e : Engine) : Prop :=
  ∀ ai a, e.automations[ai]? = some a → 1 ≤ a.maxRuns ∧ (runsOf e ai).length ≤ cap a

end HALean.Automation

namespace HALean.Automation
open Lean

/-- The invariant: no script entities, and `Bounded`. -/
def Inv (e : Engine) : Prop := e.scripts = [] ∧ Bounded e

end HALean.Automation

namespace HALean.Automation
open Lean

/-- `m` keeps the invariant (whatever it returns). Irreducible, so that
`intro` never looks inside. -/
@[irreducible] def Pres {α : Type} (m : EM α) : Prop := ∀ s, Inv s.1 → Inv (m.run s).2.1

end HALean.Automation

namespace HALean.Automation
open Lean

/-- Every handler of `h` keeps the invariant. -/
structure HPres (h : Handlers) : Prop where
  drive : ∀ r, Pres (h.drive r)
  finishRun : ∀ r x, Pres (h.finishRun r x)
  releaseQueue : ∀ ai, Pres (h.releaseQueue ai)
  finishBranch : ∀ p k x, Pres (h.finishBranch p k x)
  answer : ∀ c x, Pres (h.answer c x)
  continueNow : ∀ c, Pres (h.continueNow c)
  stopRun : ∀ id b, Pres (h.stopRun id b)
  cancelRun : ∀ id, Pres (h.cancelRun id)
  startScript : ∀ ai vs c st, Pres (h.startScript ai vs c st)
  callLocal : ∀ c ops, Pres (h.callLocal c ops)

end HALean.Automation

namespace HALean.Automation
open Lean

/-- What the theorem asks of an input: an `init` gives every automation a
`max` of at least 1 (the decoder gives at least 2, as HA does). -/
def Input.ok : Input → Prop
  | .init autos .. => ∀ a ∈ autos, 1 ≤ a.maxRuns
  | _ => True

end HALean.Automation

namespace HALean.Automation
open Lean

/-- The variables the firing trigger defines itself (none for most). -/
def ownVars (a : Automation) (tv : TriggerVars) : List (String × Complex) :=
  ((a.triggers.find? (·.idx == tv.idx)).map (·.variables)).getD []

/-- What they are rendered in: `trigger` only. -/
def ownEnv (e : Engine) (tv : TriggerVars) : CondEnv :=
  { e.condEnv with vars := [("trigger", tv.value)] }

/-- The environment an automation's `variables` are rendered in: `this`
(when the automation has an entity), then `trigger` and the trigger's own
variables (`runVars`, rendered in `ownEnv`). -/
def trigEnv (e : Engine) (ai : Nat) (a : Automation) (tv : TriggerVars)
    (runVars : List (String × Template.Value)) : CondEnv :=
  { states := e.condEnv.states, now := e.condEnv.now, triggerId := some tv.id,
    vars := (match a.entityId with
        | some eid => [("this", thisValue e ai a eid)]
        | none => []) ++ runVars,
    location := e.condEnv.location }

/-- The environment its conditions are checked in: the rendered variables. -/
def condEnvOf (e : Engine) (tv : TriggerVars) (vars : List (String × Template.Value)) : CondEnv :=
  { states := e.condEnv.states, now := e.condEnv.now, triggerId := some tv.id, vars,
    location := e.condEnv.location }

/-- The run a trigger starts: its variables, with `context` set over them. -/
def newRun (e : Engine) (ai : Nat) (a : Automation) (tv : TriggerVars)
    (vars : List (String × Template.Value)) (wait : Wait) : Run :=
  { id := e.nextRunId, autoIdx := ai, triggerId := tv.id, vars := setVar vars "context" contextValue,
    frames := [.seq a.actions false], wait }

/-- The engine once the run is added: a fresh id is used up and
`last_triggered` is now. -/
def withRun (e : Engine) (ai : Nat) (run : Run) : Engine :=
  { e with runs := e.runs ++ [run], nextRunId := e.nextRunId + 1,
           lastTriggered := (e.lastTriggered.filter (·.1 != ai)) ++ [(ai, (e.now.utc : Int) * 1000)] }

/-- A key counts as given when it is present and not `None`. -/
def Given (j : Json) (k : String) : Prop := ∃ v, field? j k = some v ∧ v ≠ .null


/-- What the run-mode decision is, case by case (helper for `admit_exact`). -/
def _root_.HALeanSpec.admitTable (mode : Mode) (m n : Nat) : Admit :=
  if n = 0 then .start else
  match mode with
  | .single => .reject "Already running"
  | .restart => .restart
  | .queued => if n = m then .reject "Maximum number of runs exceeded" else .enqueue
  | .parallel => if n = m then .reject "Maximum number of runs exceeded" else .start

/-- The environment a script's `step` checks conditions in. -/
def _root_.HALeanSpec.stepEnv (ctx : ExecCtx) (r : Run) : CondEnv :=
  { ctx.env with triggerId := some r.triggerId, vars := r.scopeVars }

/-- `choose`: the first option whose list passes, else the default (or nothing). -/
def _root_.HALeanSpec.chooseNext (env : CondEnv) (opts : List (List Condition × List Action))
    (dflt : Option (List Action)) (as : List Action) (c : Bool) (rest : List Frame) : List Frame :=
  match opts.find? (fun (cs, _) => testConditions env cs == some true), dflt with
  | some (_, body), _ => .seq body false :: .seq as c :: rest
  | none, some body => .seq body false :: .seq as c :: rest
  | none, none => .seq as c :: rest

/-- An action as written with `continue_on_error: true` (`coe`), or without it. -/
def _root_.HALeanSpec.wrapCoe (coe : Bool) (a : Action) : Action :=
  if coe then .continueOnError a else a

/-- `chooseNext` for a `choose` written with `continue_on_error: coe`: the chosen body runs
with that flag. -/
def _root_.HALeanSpec.chooseNextC (coe : Bool) (env : CondEnv)
    (opts : List (List Condition × List Action)) (dflt : Option (List Action)) (as : List Action)
    (c : Bool) (rest : List Frame) : List Frame :=
  match opts.find? (fun (cs, _) => testConditions env cs == some true), dflt with
  | some (_, body), _ => .seq body coe :: .seq as c :: rest
  | none, some body => .seq body coe :: .seq as c :: rest
  | none, none => .seq as c :: rest

end HALean.Automation

namespace HALeanSpec
open Lean HALean.Automation

/-- `vol.In(SCRIPT_MODE_CHOICES)` with default `single`: the mode a `mode` value configures
(`none`: the value is refused). -/
def ModeOf : Option Json → Option Mode
  | none => some .single
  | some (.str "single") => some .single
  | some (.str "restart") => some .restart
  | some (.str "queued") => some .queued
  | some (.str "parallel") => some .parallel
  | _ => none

end HALeanSpec
