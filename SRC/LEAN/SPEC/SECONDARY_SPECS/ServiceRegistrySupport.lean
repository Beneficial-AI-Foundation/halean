/-
  Secondary specs of the service registry: the lower-case invariant that the
  primary specs in `SPECS_FOR_HUMANS/Correctness/ServiceRegistry.lean` assume,
  and two statements whose proofs other specs there use. Not listed in
  `specs.csv`.
-/
import HALean.Core.ServiceRegistry

namespace HALean.Core

/-- Every domain and service key is lowercase (`_async_register` lowercases). -/
def Registry.WF (r : Registry) : Prop :=
  ∀ p ∈ r, p.1.toLower = p.1 ∧ ∀ q ∈ p.2, q.1.toLower = q.1

/-- Removing a service keeps every domain and service name in lower case. -/
def wf_remove_spec : Prop :=
  ∀ (r : Registry) (d s : String) (now : Millis) (hwf : r.WF),
    (r.remove d s now).1.WF

/-- After a service is removed, the list of services reports it as no longer available under any spelling of its domain and name that differs only in capital letters. -/
def has_after_remove_spec : Prop :=
  ∀ (r : Registry) (d s d' s' : String) (now : Millis) (hd : d'.toLower = d.toLower) (hs : s'.toLower = s.toLower),
    (r.remove d s now).1.hasService d' s' = false

/-- If every name in the list is stored in lower case, asking a service for a response without waiting for the call to finish is refused with a validation error saying the call must wait. -/
def call_return_response_needs_blocking_spec : Prop :=
  ∀ (r : Registry) (hwf : r.WF) (a : CallArgs) (now : Millis) (svc : Service) (hl : r.lookup a.domain.toLower a.service.toLower = some svc) (hrr : a.returnResponse = true) (hb : a.blocking = false),
    r.asyncCall a now = { result := .error (serviceValidationError "service_should_be_blocking"
        [("return_response", "return_response=True"), ("non_blocking_argument", "blocking=False")]) }

end HALean.Core
