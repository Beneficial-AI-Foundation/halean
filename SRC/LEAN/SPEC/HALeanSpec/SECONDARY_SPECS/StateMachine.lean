/-
  State machine (secondary specs: used by the proofs of other specs)

  Storing, removing and reserving entity states (`hass.states`).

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

namespace HALean.Core.StateMachine
open Lean HALean.Template

/--SECONDARY SPEC
`hass.states.async_set` succeeds exactly when the id is ASCII, `str()` of the new state succeeds
with at most 255 characters, and `async_set_internal` succeeds on the lower-cased id, that string
and `attributes or {}`; it then gives the same result.
-/
def _root_.HALeanSpec.asyncSet_bridge : Prop :=
  ∀ (sm : StateMachine) (eid : String) (v : Value) (attrs : Option Json) (force : Bool)
    (ctx : Option Context) (ts : Int) (r : StateMachine × List SMEvent),
    sm.asyncSet eid v attrs force ctx ts = .ok r ↔
      HALean.Core.isAscii eid = true ∧ ∃ st, pyStr v = .ok st ∧ st.length ≤ MAX_LENGTH_STATE_STATE ∧
        sm.asyncSetInternal (lowerAscii eid) st (some (HALeanSpec.normAttrs attrs)) force ctx ts = .ok r

end HALean.Core.StateMachine
