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

/--SECONDARY SPEC
For a registry whose names are all lower case, a call to a registered service without a schema
that breaks none of the `return_response` rules fires exactly one `call_service` event and returns
what the handler's outcome gives.
-/
def _root_.HALeanSpec.call_valid_reaches_handler : Prop :=
  ∀ (r : Registry) (_hwf : r.WF) (a : CallArgs) (now : Millis) (svc : Service)
    (_hl : r.lookup a.domain.toLower a.service.toLower = some svc)
    (_hrc : responseCheck a svc.supportsResponse = none) (_hsch : svc.schema = none),
    (r.asyncCall a now).events.map (·.eventType) = ["call_service"]
    ∧ (r.asyncCall a now).result =
      (finishCall a (HALeanSpec.callOf a) (runHandler svc.handler (HALeanSpec.callOf a))).1

end HALean.Core
