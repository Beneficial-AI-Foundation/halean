/-
  Helpers (secondary specs: used by the proofs of other specs)

  The helper entities: input_boolean, input_number, input_select, counter, timer.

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

namespace HALean.Helpers.Counter
open HALean.Core HALean.Template

/--SECONDARY SPEC
When a counter has a maximum, the value it computes for its next state is never above that
maximum.
-/
def _root_.HALeanSpec.counter_clamp_le_max : Prop :=
  ∀ {c : Config} {m : Int} (hm : c.maximum = some m) (v : Int),
    clamp c v ≤ m

end HALean.Helpers.Counter

namespace HALean.Helpers.Counter
open HALean.Core HALean.Template

/--SECONDARY SPEC
When a counter has a minimum that is not above its maximum (if it has one), the value it computes
for its next state is never below that minimum.
-/
def _root_.HALeanSpec.counter_min_le_clamp : Prop :=
  ∀ {c : Config} {m : Int} (hm : c.minimum = some m) (hM : ∀ M', c.maximum = some M' → m ≤ M') (v : Int),
    m ≤ clamp c v

end HALean.Helpers.Counter
