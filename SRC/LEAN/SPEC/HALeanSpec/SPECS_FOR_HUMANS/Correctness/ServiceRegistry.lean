/-
  Service registry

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

/--PRIMARY SPEC
Service names are not case-sensitive for ASCII letters: after registering a service (for example
`Light.Turn_On`), the registry reports that it has the service under every spelling with the same
ASCII lower-case form. (Non-ASCII names are outside the model; the drivers refuse them.)
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.has_after_register : Prop :=
  ∀ (r : Registry) (d s d' s' : String) (svc : Service) (now : Millis) (hd : d'.toLower = d.toLower) (hs : s'.toLower = s.toLower),
    (r.register d s svc now).1.hasService d' s' = true

end HALean.Core

namespace HALean.Core

/--PRIMARY SPEC
After a service is removed, the registry reports that it does not have it under any spelling that
differs only in ASCII letter case, and (for a registry whose names are all lower case) calling it
fails with "service not found", fires no event and logs nothing. (Non-ASCII names are outside the
model; the drivers refuse them.)
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.service_removed : Prop :=
  (∀ (r : Registry) (d s d' s' : String) (now : Millis) (hd : d'.toLower = d.toLower) (hs : s'.toLower = s.toLower),
    (r.remove d s now).1.hasService d' s' = false)
  ∧ (∀ (r : Registry) (hwf : r.WF) (d s : String) (now now' : Millis) (a : CallArgs) (hd : a.domain.toLower = d.toLower) (hs : a.service.toLower = s.toLower),
    (r.remove d s now).1.asyncCall a now' =
    { result := .error (serviceNotFound d.toLower s.toLower) })

end HALean.Core

namespace HALean.Core

/--PRIMARY SPEC
For a registry whose names are all lower case, calling a registered service is refused with a
validation error, before any schema check, event or handler, when the caller asks for a response
without waiting for the call to finish, when it asks for a response from a service that gives
none, or when it does not ask for a response from a service that only works with one.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.service_return_response_rules : Prop :=
  (∀ (r : Registry) (hwf : r.WF) (a : CallArgs) (now : Millis) (svc : Service) (hl : r.lookup a.domain.toLower a.service.toLower = some svc) (hrr : a.returnResponse = true) (hb : a.blocking = false),
    r.asyncCall a now = { result := .error (serviceValidationError "service_should_be_blocking"
    [("return_response", "return_response=True"), ("non_blocking_argument", "blocking=False")]) })
  ∧ (∀ (r : Registry) (hwf : r.WF) (a : CallArgs) (now : Millis) (svc : Service) (hl : r.lookup a.domain.toLower a.service.toLower = some svc) (hnone : svc.supportsResponse = .none) (hrr : a.returnResponse = true),
    ∃ key ph, r.asyncCall a now = { result := .error (serviceValidationError key ph) })
  ∧ (∀ (r : Registry) (hwf : r.WF) (a : CallArgs) (now : Millis) (svc : Service) (hl : r.lookup a.domain.toLower a.service.toLower = some svc) (honly : svc.supportsResponse = .only) (hrr : a.returnResponse = false),
    r.asyncCall a now = { result := .error (serviceValidationError "service_lacks_response_request"
    [("return_response", "return_response=True")]) })

end HALean.Core

namespace HALean.Core

/--PRIMARY SPEC
Registering a service stores it under its ASCII lower-case names, and registering or removing one
service leaves the entry of every service whose ASCII lower-case names differ unchanged. (Non-ASCII
names are outside the model; the drivers refuse them.)
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.registry_frame : Prop :=
  (∀ (r : Registry) (d s : String) (svc : Service) (now : Millis),
    (r.register d s svc now).1.lookup d.toLower s.toLower = some svc)
  ∧ (∀ (r : Registry) (d s d' s' : String) (svc : Service) (now : Millis),
    (d'.toLower, s'.toLower) ≠ (d.toLower, s.toLower) →
    (r.register d s svc now).1.lookup d'.toLower s'.toLower = r.lookup d'.toLower s'.toLower)
  ∧ (∀ (r : Registry) (d s d' s' : String) (now : Millis),
    (d'.toLower, s'.toLower) ≠ (d.toLower, s.toLower) →
    (r.remove d s now).1.lookup d'.toLower s'.toLower = r.lookup d'.toLower s'.toLower)

end HALean.Core

namespace HALean.Core

/--PRIMARY SPEC
Registering or removing a service keeps every domain and service name in the registry in ASCII
lower case (no letter A-Z). (Non-ASCII names are outside the model; the drivers refuse them.)
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.registry_names_lowercase : Prop :=
  (∀ (r : Registry) (d s : String) (svc : Service) (now : Millis) (hwf : r.WF),
    (r.register d s svc now).1.WF)
  ∧ (∀ (r : Registry) (d s : String) (now : Millis) (hwf : r.WF),
    (r.remove d s now).1.WF)

end HALean.Core

namespace HALean.Core
open HALean.Template

/--PRIMARY SPEC
For a registry whose names are all lower case, a call to a registered service without a schema
that breaks none of the `return_response` rules (it does not ask for a response without waiting, or
from a service that gives none, and does ask for one from a service that only works with one) fires
exactly one `call_service` event and returns what the handler's outcome gives: `None` for a call
that does not wait, the handler's error for one that waits, `None` for one that waits without asking
for a response, and the handler's dict for one that waits and asks for one.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.call_valid_reaches_handler : Prop :=
  (∀ (r : Registry) (_hwf : r.WF) (a : CallArgs) (now : Millis) (svc : Service)
    (_hl : r.lookup a.domain.toLower a.service.toLower = some svc)
    (_hb : a.returnResponse = true → a.blocking = true)
    (_hn : a.returnResponse = true → svc.supportsResponse ≠ .none)
    (_ho : svc.supportsResponse = .only → a.returnResponse = true)
    (_hsch : svc.schema = none),
    (r.asyncCall a now).events.map (·.eventType) = ["call_service"]
    ∧ (r.asyncCall a now).result =
      (finishCall a (HALeanSpec.callOf a) (runHandler svc.handler (HALeanSpec.callOf a))).1)
  -- what the handler's outcome gives
  ∧ (∀ a c res, a.blocking = false → (finishCall a c res).1 = .ok .none)
  ∧ (∀ a c e, a.blocking = true → (finishCall a c (.error e)).1 = .error e)
  ∧ (∀ a c v, a.blocking = true → a.returnResponse = false → (finishCall a c (.ok v)).1 = .ok .none)
  ∧ (∀ a c kvs, a.blocking = true → a.returnResponse = true →
      (finishCall a c (.ok (.dict kvs))).1 = .ok (.dict kvs))

end HALean.Core

namespace HALean.Core.Hass
open HALean.Core HALean.Core.EventBus

/--PRIMARY SPEC
In the joined core (state machine, event bus and service registry run together), awaiting a service
call that the registry refuses (unknown service, a `return_response` rule, or the schema) raises
exactly that error, writes no output, fires no `call_service` event and leaves the whole core
unchanged. This is stated for a call that carries its context and that the model supports. This
holds for a call awaited anywhere in the core (by the driver, a script or a service handler), below
the call-depth limit.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.hass_call_refused : Prop :=
  (∀ (now : Nat) (h : Hass) (a : CallArgs) (c : Context) (e : PyError),
    h.services.unsupportedCall? a = none → a.context = some c →
    h.services.prepareCall a c = .error e →
    step now h (.call a) = (h, [], .error e))
  -- the same for a call awaited anywhere in the core (a script, a handler), below the depth limit
  ∧ (∀ (n : Nat) (env : Env) (h : Hass) (a : CallArgs) (c : Context) (e : PyError),
      env.depth < MAX_CALL_DEPTH → h.services.unsupportedCall? a = none → a.context = some c →
      h.services.prepareCall a c = .error e → callService (n + 1) env h a = (h, [], .err e))

end HALean.Core.Hass
