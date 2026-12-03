/-
  Scheduler (secondary specs: used by the proofs of other specs)

  The joined core's event loop: the queue of ready work and pending tasks.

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

namespace HALean.Core.Hass
open HALean.Core HALean.Core.EventBus

/--SECONDARY SPEC
Nothing that runs without waiting (firing, delivering, listeners, scripts, service calls, starting
or parking tasks, resolving futures) reorders the event loop's queue of ready work: it only adds
to its end, and the main task's remaining work is untouched.
-/
def _root_.HALeanSpec.hass_keeps_ready_queue : Prop :=
  ∀ (n : Nat),
    (∀ now h q, Keeps h (fireInternal n now h q).1) ∧
    (∀ now h qs, Keeps h (fireList n now h qs).1) ∧
    (∀ now q h ev js, Keeps h (dispatchLoop n now q h ev js).1) ∧
    (∀ now h, Keeps h (drain n now h).1) ∧
    (∀ now h job ev, Keeps h (runListener n now h job ev).1) ∧
    (∀ now h job ev, Keeps h (runJob n now h job ev).1) ∧
    (∀ env h as, Keeps h (runActions n env h as).1) ∧
    (∀ env h a, Keeps h (runAction n env h a).1) ∧
    (∀ env h a, Keeps h (callService n env h a).1)

end HALean.Core.Hass
