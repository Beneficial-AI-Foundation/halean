/-
  Conditions

  How `and`, `or`, `not` and lists of conditions combine, as HALean's Lean model of Home Assistant's condition code does (the agreement with Home Assistant itself is by reading and tests, not proved).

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
A `not` condition gives exactly the opposite of an `or` of the same conditions (an error stays an
error). The condition checker evaluates every `not` condition and every `or` condition this way,
over that condition's own list of conditions.
-/
def _root_.HALeanSpec.condition_not_is_negated_or : Prop :=
  (∀ (env : CondEnv) (cs : List Condition) (errs : List String),
    evalNot env cs errs = (evalOr env cs errs).negate)
  ∧ (∀ (env : CondEnv) (cs : List Condition), evalCond env (.not cs) = evalNot env cs [])
  ∧ (∀ (env : CondEnv) (cs : List Condition), evalCond env (.or cs) = evalOr env cs [])

end HALean.Automation

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
An empty `and` is true and an empty `or` is false. A disabled condition gives "no result" (Home
Assistant's `None`), which `not` treats as false, so `not` of a disabled condition is true, while
an `and` of only disabled conditions is true. A "no result" anywhere in a `not`'s list is skipped:
the `not` gives the same answer as without it.
-/
def _root_.HALeanSpec.condition_edge_cases : Prop :=
  (∀ (env : CondEnv),
    evalCond env (.and []) = .ok (some true))
  ∧ (∀ (env : CondEnv),
    evalCond env (.or []) = .ok (some false))
  ∧ (∀ (env : CondEnv),
    evalCond env .disabled = .ok none)
  ∧ (∀ (env : CondEnv),
    evalCond env (.not [.disabled]) = .ok (some true))
  ∧ (∀ (env : CondEnv) (n : Nat),
    evalAnd env (List.replicate n .disabled) [] = .ok (some true))
  ∧ (∀ (env : CondEnv) (pre : List Condition) (c : Condition) (post : List Condition),
    evalCond env c = .ok none →
    evalCond env (.not (pre ++ c :: post)) = evalCond env (.not (pre ++ post)))

end HALean.Automation

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
A script's list of conditions passes exactly when none of them is false or fails, and it comes out
false exactly when some condition is false and all the conditions before it passed. The
conditions of a script's `if`, `choose`, `repeat while` and `repeat until` pass exactly when that
is so: `if` takes its `then` branch only when its list passes (else its `else` branch, or nothing),
`choose` takes the first option whose list passes (else its default, or nothing), a `while` loop
ends as soon as its list does not pass, and an `until` loop ends as soon as its list does not come
out false.
-/
def _root_.HALeanSpec.script_conditions_exact : Prop :=
  (((∀ (env : CondEnv) (cs : List Condition),
     testConditions env cs = some true ↔
     ∀ c ∈ cs, ∃ r, evalCond env c = .ok r ∧ r ≠ some false)
   ∧ (∀ (env : CondEnv) (cs : List Condition),
     testConditions env cs = some false ↔
     ∃ pre c post, cs = pre ++ c :: post ∧ evalCond env c = .ok (some false) ∧
     ∀ p ∈ pre, ∃ r, evalCond env p = .ok r ∧ r ≠ some false))
   ∧ (∀ (ctx : ExecCtx) (r : Run) (cs : List Condition) (th : List Action)
       (el : Option (List Action)) (as : List Action) (c : Bool) (rest : List Frame),
       r.frames = .seq (.ifThen cs th el :: as) c :: rest →
       step ctx r =
         (.next { r with frames :=
           if testConditions (HALeanSpec.stepEnv ctx r) cs = some true then .seq th false :: .seq as c :: rest
           else (el.map fun body => .seq body false :: .seq as c :: rest).getD (.seq as c :: rest) },
           [], ctx))
   ∧ (∀ (ctx : ExecCtx) (r : Run) (opts : List (List Condition × List Action))
       (dflt : Option (List Action)) (as : List Action) (c : Bool) (rest : List Frame),
       r.frames = .seq (.choose opts dflt :: as) c :: rest →
       step ctx r =
         (.next { r with frames := HALeanSpec.chooseNext (HALeanSpec.stepEnv ctx r) opts dflt as c rest },
           [], ctx))
   ∧ (∀ (ctx : ExecCtx) (r : Run) (i : Nat) (cs : List Condition) (body : List Action) (c : Bool)
       (ov : Option Template.Value) (rest : List Frame),
       r.frames = .repeatWhile i cs body c ov :: rest →
       testConditions { HALeanSpec.stepEnv ctx r with
         vars := ("repeat", repeatVar (i + 1) none none) :: r.vars } cs ≠ some true →
       step ctx r = (.next { r with frames := rest }, [], ctx))
   ∧ (∀ (ctx : ExecCtx) (r : Run) (i : Nat) (cs : List Condition) (body : List Action) (c : Bool)
       (ov : Option Template.Value) (rest : List Frame),
       r.frames = .repeatUntil i cs body c ov :: rest → i ≠ 0 →
       testConditions (HALeanSpec.stepEnv ctx r) cs ≠ some false →
       step ctx r = (.next { r with frames := rest }, [], ctx)))
  -- `if` and `choose` written with `continue_on_error` (or without): the body runs with that flag
  ∧ (∀ (ctx : ExecCtx) (r : Run) (coe : Bool) (cs : List Condition) (th : List Action)
      (el : Option (List Action)) (as : List Action) (c : Bool) (rest : List Frame),
      r.frames = .seq (HALeanSpec.wrapCoe coe (.ifThen cs th el) :: as) c :: rest →
      step ctx r =
        (.next { r with frames :=
          if testConditions (HALeanSpec.stepEnv ctx r) cs = some true then .seq th coe :: .seq as c :: rest
          else (el.map fun body => .seq body coe :: .seq as c :: rest).getD (.seq as c :: rest) },
          [], ctx))
  ∧ (∀ (ctx : ExecCtx) (r : Run) (coe : Bool) (opts : List (List Condition × List Action))
      (dflt : Option (List Action)) (as : List Action) (c : Bool) (rest : List Frame),
      r.frames = .seq (HALeanSpec.wrapCoe coe (.choose opts dflt) :: as) c :: rest →
      step ctx r =
        (.next { r with frames := HALeanSpec.chooseNextC coe (HALeanSpec.stepEnv ctx r) opts dflt as c rest },
          [], ctx))

end HALean.Automation

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
In a time condition, a `before` or `after` value that is not text is refused when the automation's
time bounds are read, as Home Assistant's schema refuses it; it is never treated as absent (an
unquoted `after: 22:00:00`, which YAML reads as the number 79200, is an error, not "no bound").
An absent `before` or `after` is no bound, and only an absent one; and a text bound that
`parse_time` reads as a time of day is that time (the reader gives a fixed time exactly for such a
text; `parse_time` is the model of `parseTimeSeconds_iff`).
(That the condition decoder calls this reader is not proved: the decoder is a `partial` function.)
-/
def _root_.HALeanSpec.timeBound_refuses_nonstring : Prop :=
  (∀ (j : Json) (k : String) (v : Json), field? j k = some v → v.getStr?.toOption = none →
    ∃ e, timeBound? j k = .error e)
  -- an absent key is no bound, and only an absent key
  ∧ (∀ (j : Json) (k : String), timeBound? j k = .ok none ↔ field? j k = none)
  -- a text bound read as a time of day is that time
  ∧ (∀ (j : Json) (k : String) (us : Nat), timeBound? j k = .ok (some (.fixed us)) ↔
      ∃ s sec, str? j k = some s ∧ HALean.Template.ParseTimeSpec s sec ∧ us = sec * 1000000)

end HALean.Automation

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
An action's `continue_on_error` (and a `stop` action's `error`) is read as Home Assistant's
`cv.boolean` reads it: absent is off, true, a non-zero number or a yes word turns it on, false, zero
or a no word leaves it off, and any other value is refused. The yes and no words are those that
`cvBooleanText_iff` lists: text is read by `cvBooleanText`, the reader of that row. (That the action
decoder calls this reader is not proved: the decoder is a `partial` function. The configuration's
JSON value is turned into a template value by `Value.ofJson`, also a `partial` function: that a JSON
boolean or string arrives unchanged, and a JSON number as the same number up to floating-point
rounding (so `1e-400` arrives as 0, as Python reads it), is tested, not proved.)
-/
def _root_.HALeanSpec.continue_on_error_cv_boolean : Prop :=
  (∀ (j : Json) (k : String) (b : Bool), cvBoolField j k = .ok b ↔
     (field? j k = none ∧ b = false) ∨
     ∃ v, field? j k = some v ∧ Template.cvBoolean (Template.Value.ofJson v) = some b)
  ∧ (∀ (b : Bool), Template.cvBoolean (.bool b) = some b)
  ∧ (∀ (i : Int), Template.cvBoolean (.int i) = some (i != 0))
  ∧ (∀ (f : Float), Template.cvBoolean (.float f) = some (f != 0))
  -- text is read by `cvBooleanText`, which `cvBooleanText_iff` pins to Home Assistant's words
  ∧ (∀ (s : String), Template.cvBoolean (.str s) = Template.cvBooleanText s)
  ∧ (∀ (v : Template.Value), (∀ b, v ≠ .bool b) → (∀ i, v ≠ .int i) → (∀ f, v ≠ .float f) →
      (∀ s, v ≠ .str s) → Template.cvBoolean v = none)

end HALean.Automation

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
An `and` condition is false exactly when one of its conditions is false (even if another one
failed), and it never comes out as "disabled". The condition checker evaluates every `and` condition
this way, over that condition's own list of conditions.
-/
def _root_.HALeanSpec.condition_and_false_exact : Prop :=
  (∀ (env : CondEnv) (cs : List Condition) (errs : List String),
    evalAnd env cs errs = .ok (some false) ↔ ∃ c ∈ cs, evalCond env c = .ok (some false))
  ∧ (∀ (env : CondEnv) (cs : List Condition) (errs : List String),
    evalAnd env cs errs ≠ .ok none)
  ∧ (∀ (env : CondEnv) (cs : List Condition), evalCond env (.and cs) = evalAnd env cs [])

end HALean.Automation

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
An `or` condition (given the errors collected so far) is true exactly when one of its conditions
is true; it is false exactly when no error was collected and none of its conditions is true or
fails; it never comes out as "disabled". The condition checker evaluates every `or` condition this
way, over that condition's own list of conditions.
-/
def _root_.HALeanSpec.condition_or_exact : Prop :=
  ((∀ (env : CondEnv) (cs : List Condition) (errs : List String),
    evalOr env cs errs = .ok (some true) ↔ ∃ c ∈ cs, evalCond env c = .ok (some true))
  ∧ (∀ (env : CondEnv) (cs : List Condition) (errs : List String),
    evalOr env cs errs = .ok (some false) ↔
    errs = [] ∧ ∀ c ∈ cs, ∃ r, evalCond env c = .ok r ∧ r ≠ some true)
  ∧ (∀ (env : CondEnv) (cs : List Condition) (errs : List String),
    evalOr env cs errs ≠ .ok none))
  ∧ (∀ (env : CondEnv) (cs : List Condition), evalCond env (.or cs) = evalOr env cs [])

end HALean.Automation

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
An automation's conditions pass exactly when none of them is false and none of them fails with an
error. When the automation is triggered and its variables render, a failing condition list stops
the trigger without changing the engine (only a debug log line is written), and a passing one lets
the run-mode decision start the run.
-/
def _root_.HALeanSpec.automation_conditions_exact : Prop :=
  (∀ (env : CondEnv) (cs : List Condition),
    checkAutomationConditions env cs = true ↔
    ∀ c ∈ cs, ∃ r, evalCond env c = .ok r ∧ r ≠ some false)
  ∧ (∀ (ai : Nat) (tv : TriggerVars) (e : Engine) (acc : List Cmd) (a : Automation)
       (runVars vars : List (String × Template.Value)),
      e.automations[ai]? = some a →
      renderVariables (ownEnv e tv) (ownVars a tv) = .ok runVars →
      renderVariables (trigEnv e ai a tv runVars) a.variables = .ok vars →
      checkAutomationConditions (condEnvOf e tv vars) a.conditions = false →
      (triggerAutomation ai tv).run (e, acc) =
        ((), (e, acc ++ [.log "debug" s!"{a.alias}: conditions not met"])))
  ∧ (∀ (ai : Nat) (tv : TriggerVars) (e : Engine) (acc : List Cmd) (a : Automation)
       (runVars vars : List (String × Template.Value)),
      e.automations[ai]? = some a →
      renderVariables (ownEnv e tv) (ownVars a tv) = .ok runVars →
      renderVariables (trigEnv e ai a tv runVars) a.variables = .ok vars →
      checkAutomationConditions (condEnvOf e tv vars) a.conditions = true →
      admit a.mode a.maxRuns (runsOf e ai).length = .start →
      (triggerAutomation ai tv).run (e, acc) =
        (drive (newRun e ai a tv vars .ready)).run
          (withRun e ai (newRun e ai a tv vars .ready),
           acc ++ [.automationTriggered a.id a.alias tv.description]))

end HALean.Automation
