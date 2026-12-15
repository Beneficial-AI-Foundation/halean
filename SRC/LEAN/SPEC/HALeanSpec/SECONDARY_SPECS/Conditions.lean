/-
  Conditions (secondary specs: used by the proofs of other specs)

  How `and`, `or`, `not` and lists of conditions combine in HALean. That Home Assistant combines
  them the same way is tested against the pinned release, not proved.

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
An `and` condition (given the errors collected so far) is true exactly when no error was collected
and none of its conditions is false or fails. Disabled conditions inside it are skipped, as in
Home Assistant.
-/
def _root_.HALeanSpec.condition_and_true_exact : Prop :=
  ∀ (env : CondEnv) (cs : List Condition) (errs : List String),
    evalAnd env cs errs = .ok (some true) ↔
    errs = [] ∧ ∀ c ∈ cs, ∃ r, evalCond env c = .ok r ∧ r ≠ some false

end HALean.Automation

namespace HALean.Automation
open Lean

/--SECONDARY SPEC
An `and`, `or` or `not` condition is evaluated by combining its own list of conditions as an
`and`, an `or` or a `not` of that list.
-/
def _root_.HALeanSpec.condition_dispatch : Prop :=
  ∀ (env : CondEnv) (cs : List Condition),
    evalCond env (.and cs) = evalAnd env cs [] ∧
    evalCond env (.or cs) = evalOr env cs [] ∧
    evalCond env (.not cs) = evalNot env cs []

end HALean.Automation
