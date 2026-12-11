/-
  The service registry's invariant.

  Definitions used only to state specs (moved here from the proof files, with
  their names and namespaces unchanged, so the proofs and the specs share them).
-/
import CODE.HALean.Core.ServiceRegistry

namespace HALean.Core

/-- Every domain and service key is lowercase (`_async_register` lowercases). -/
def Registry.WF (r : Registry) : Prop :=
  ∀ p ∈ r, p.1.toLower = p.1 ∧ ∀ q ∈ p.2, q.1.toLower = q.1

end HALean.Core

namespace HALeanSpec
open HALean.Core

/-- The `ServiceCall` a call without a schema hands its handler. -/
def callOf (a : CallArgs) : ServiceCall :=
  { domain := a.domain.toLower, service := a.service.toLower,
    data := mergeTarget (a.data.getD []) a.target, context := a.context.getD Registry.freshContext,
    returnResponse := a.returnResponse }

end HALeanSpec
