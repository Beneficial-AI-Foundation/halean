/-
  Conditions

  How `and`, `or`, `not` and lists of conditions combine, exactly as Home Assistant does.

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

/--PRIMARY SPEC
An `and` condition (given the errors collected so far) is true exactly when no error was collected
and none of its conditions is false or fails; it is false exactly when one of its conditions is
false; it never comes out as "disabled". Disabled conditions inside it are skipped, as in Home
Assistant.
-/
def _root_.HALeanSpec.condition_and_exact : Prop :=
  (∀ (env : CondEnv) (cs : List Condition) (errs : List String),
    evalAnd env cs errs = .ok (some true) ↔
    errs = [] ∧ ∀ c ∈ cs, ∃ r, evalCond env c = .ok r ∧ r ≠ some false)
  ∧ (∀ (env : CondEnv) (cs : List Condition) (errs : List String),
    evalAnd env cs errs = .ok (some false) ↔ ∃ c ∈ cs, evalCond env c = .ok (some false))
  ∧ (∀ (env : CondEnv) (cs : List Condition) (errs : List String),
    evalAnd env cs errs ≠ .ok none)

end HALean.Automation

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
An `or` condition (given the errors collected so far) is true exactly when one of its conditions
is true; it is false exactly when no error was collected and none of its conditions is true or
fails; it never comes out as "disabled".
-/
def _root_.HALeanSpec.condition_or_exact : Prop :=
  (∀ (env : CondEnv) (cs : List Condition) (errs : List String),
    evalOr env cs errs = .ok (some true) ↔ ∃ c ∈ cs, evalCond env c = .ok (some true))
  ∧ (∀ (env : CondEnv) (cs : List Condition) (errs : List String),
    evalOr env cs errs = .ok (some false) ↔
    errs = [] ∧ ∀ c ∈ cs, ∃ r, evalCond env c = .ok r ∧ r ≠ some true)
  ∧ (∀ (env : CondEnv) (cs : List Condition) (errs : List String),
    evalOr env cs errs ≠ .ok none)

end HALean.Automation

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
A `not` condition gives exactly the opposite of an `or` of the same conditions (an error stays an
error).
-/
def _root_.HALeanSpec.condition_not_is_negated_or : Prop :=
  ∀ (env : CondEnv) (cs : List Condition) (errs : List String),
    evalNot env cs errs = (evalOr env cs errs).negate

end HALean.Automation

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
An empty `and` is true and an empty `or` is false. A disabled condition gives "no result" (Home
Assistant's `None`), which `not` treats as false, so `not` of a disabled condition is true, while
an `and` of only disabled conditions is true.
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

end HALean.Automation

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
An automation's conditions pass exactly when none of them is false and none of them fails with an
error.
-/
def _root_.HALeanSpec.automation_conditions_exact : Prop :=
  ∀ (env : CondEnv) (cs : List Condition),
    checkAutomationConditions env cs = true ↔
    ∀ c ∈ cs, ∃ r, evalCond env c = .ok r ∧ r ≠ some false

end HALean.Automation

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
A script's list of conditions passes exactly when none of them is false or fails, and it comes out
false exactly when some condition is false and all the conditions before it passed.
-/
def _root_.HALeanSpec.script_conditions_exact : Prop :=
  (∀ (env : CondEnv) (cs : List Condition),
    testConditions env cs = some true ↔
    ∀ c ∈ cs, ∃ r, evalCond env c = .ok r ∧ r ≠ some false)
  ∧ (∀ (env : CondEnv) (cs : List Condition),
    testConditions env cs = some false ↔
    ∃ pre c post, cs = pre ++ c :: post ∧ evalCond env c = .ok (some false) ∧
    ∀ p ∈ pre, ∃ r, evalCond env p = .ok r ∧ r ≠ some false)

end HALean.Automation
