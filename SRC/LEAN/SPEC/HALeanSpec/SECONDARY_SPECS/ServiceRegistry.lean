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
open HALean.Template

/--SECONDARY SPEC
For a call to a registered service that has a schema and breaks none of the `return_response`
rules, `async_call` runs the handler on what the schema returns, and refuses the call with a
`MultipleInvalid` error when the schema does.
-/
def _root_.HALeanSpec.asyncCall_validates : Prop :=
  ∀ (r : Registry) (a : CallArgs) (now : Millis) (d s : String) (svc : Service) (sch : SchemaSpec),
    r.find a.domain a.service = some (d, s, svc) → responseCheck a svc.supportsResponse = none →
    svc.schema = some sch →
    (∀ processed, sch.validate (mergeTarget (a.data.getD []) a.target) = .ok processed →
      let c : ServiceCall := { domain := d, service := s, data := processed,
                               context := a.context.getD Registry.freshContext,
                               returnResponse := a.returnResponse }
      (r.asyncCall a now).result = (finishCall a c (runHandler svc.handler c)).1) ∧
    (∀ errs, sch.validate (mergeTarget (a.data.getD []) a.target) = .error (.invalid errs) →
      r.asyncCall a now =
        { result := .error { exception := "MultipleInvalid", message := multipleInvalidStr errs } })

end HALean.Core
