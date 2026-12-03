/-
  Primary specs: Correctness / ServiceRegistry.
  Statements only; the proofs are in `HALeanProofs` (theorem of the same name
  without `_spec`).
-/
import HALean.Core.ServiceRegistry
import SECONDARY_SPECS.ServiceRegistrySupport

namespace HALean.Core

/-- PRIMARY SPEC After a service is registered, the list of services reports it as available under any spelling of its domain and name that differs only in capital letters. -/
def has_after_register_spec : Prop :=
  ∀ (r : Registry) (d s d' s' : String) (svc : Service) (now : Millis) (hd : d'.toLower = d.toLower) (hs : s'.toLower = s.toLower),
    (r.register d s svc now).1.hasService d' s' = true

/-- PRIMARY SPEC If every domain and service name in the list is stored in lower case, calling a service right after it was removed (under any capitalisation of its name) fails with a "service not found" error, and the call sends no event and writes no log entry. -/
def call_after_remove_not_found_spec : Prop :=
  ∀ (r : Registry) (hwf : r.WF) (d s : String) (now now' : Millis) (a : CallArgs) (hd : a.domain.toLower = d.toLower) (hs : a.service.toLower = s.toLower),
    (r.remove d s now).1.asyncCall a now' =
      { result := .error (serviceNotFound d.toLower s.toLower) }

/-- PRIMARY SPEC If every name in the list is stored in lower case, asking a service that cannot return a response to return one is refused with a validation error. -/
def call_none_return_response_errors_spec : Prop :=
  ∀ (r : Registry) (hwf : r.WF) (a : CallArgs) (now : Millis) (svc : Service) (hl : r.lookup a.domain.toLower a.service.toLower = some svc) (hnone : svc.supportsResponse = .none) (hrr : a.returnResponse = true),
    ∃ key ph, r.asyncCall a now = { result := .error (serviceValidationError key ph) }

/-- PRIMARY SPEC If every name in the list is stored in lower case, calling a service that only works when a response is requested, without asking for a response, is refused with a validation error saying a response must be requested. -/
def call_only_needs_return_response_spec : Prop :=
  ∀ (r : Registry) (hwf : r.WF) (a : CallArgs) (now : Millis) (svc : Service) (hl : r.lookup a.domain.toLower a.service.toLower = some svc) (honly : svc.supportsResponse = .only) (hrr : a.returnResponse = false),
    r.asyncCall a now = { result := .error (serviceValidationError "service_lacks_response_request"
        [("return_response", "return_response=True")]) }

end HALean.Core
