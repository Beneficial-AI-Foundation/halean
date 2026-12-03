/-
  Service registry (secondary specs: used by the proofs of other specs)

  Registering, removing and calling services (`hass.services`).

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

namespace HALean.Core

/--SECONDARY SPEC
Registering or removing a service keeps every domain and service name in the registry in lower
case.
-/
def _root_.HALeanSpec.registry_names_lowercase : Prop :=
  (∀ (r : Registry) (d s : String) (svc : Service) (now : Millis) (hwf : r.WF),
    (r.register d s svc now).1.WF)
  ∧ (∀ (r : Registry) (d s : String) (now : Millis) (hwf : r.WF),
    (r.remove d s now).1.WF)

end HALean.Core
