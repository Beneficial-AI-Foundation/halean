/-
  Triggers

  What a state trigger matches.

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
In a state trigger, `not_to` (or `not_from`) with a list of states matches exactly the states that
`to` (or `from`) with the same list does not match, and a trigger with neither `from` nor `to`
matches every state.
-/
def _root_.HALeanSpec.state_match_from_to : Prop :=
  (∀ (vs : List Json) (v : Json),
    StateMatch.matches { values := some vs, invert := true } v
    = !StateMatch.matches { values := some vs, invert := false } v)
  ∧ (∀ (v : Json),
    StateMatch.matches {} v = true)

end HALean.Automation
