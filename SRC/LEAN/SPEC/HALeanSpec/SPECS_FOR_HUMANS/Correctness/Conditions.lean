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


end HALean.Automation

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
A `not` condition gives exactly the opposite of an `or` of the same conditions (an error stays an
error). The condition checker evaluates a `not` condition by this function and an `or` condition
by the `or` function.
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
An `and`, `or` or `not` condition is evaluated by combining its own list of conditions as an
`and`, an `or` or a `not` of that list.
-/
def _root_.HALeanSpec.condition_dispatch : Prop :=
  ∀ (env : CondEnv) (cs : List Condition),
    evalCond env (.and cs) = evalAnd env cs [] ∧
    evalCond env (.or cs) = evalOr env cs [] ∧
    evalCond env (.not cs) = evalNot env cs []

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
  ((∀ (env : CondEnv) (cs : List Condition),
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
      step ctx r = (.next { r with frames := rest }, [], ctx))

end HALean.Automation

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
In a time condition, a `before` or `after` value that is not text is refused when the automation's
time bounds are read, as Home Assistant's schema refuses it; it is never treated as absent (an
unquoted `after: 22:00:00`, which YAML reads as the number 79200, is an error, not "no bound").
(That the condition decoder calls this reader is not proved: the decoder is a `partial` function.)
-/
def _root_.HALeanSpec.timeBound_refuses_nonstring : Prop :=
  ∀ (j : Json) (k : String) (v : Json), field? j k = some v → v.getStr?.toOption = none →
    ∃ e, timeBound? j k = .error e

end HALean.Automation

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
An action's `continue_on_error` (and a `stop` action's `error`) is read as Home Assistant's
`cv.boolean` reads it: absent is off, true, a non-zero number or a yes word turns it on, false,
zero or a no word leaves it off, and any other value is refused. (That the action decoder calls
this reader is not proved: the decoder is a `partial` function.)
-/
def _root_.HALeanSpec.continue_on_error_cv_boolean : Prop :=
  ∀ (j : Json) (k : String) (b : Bool), cvBoolField j k = .ok b ↔
    (field? j k = none ∧ b = false) ∨
    ∃ v, field? j k = some v ∧ Template.cvBoolean (Template.Value.ofJson v) = some b

end HALean.Automation
