/-
  Event bus (secondary specs: used by the proofs of other specs)

  Listeners, one-time listeners and unsubscribing on the event bus (`hass.bus`).

  Each spec is stated in the namespace of the code it is about, so names read as in the code.
-/
import CODE.HALean
import SPEC.HALeanSpec.SECONDARY_SPECS.EventDelivery
import SPEC.HALeanSpec.Definitions.Conditions
import SPEC.HALeanSpec.Definitions.Engine
import SPEC.HALeanSpec.Definitions.EntityIds
import SPEC.HALeanSpec.Definitions.EventBus
import SPEC.HALeanSpec.Definitions.Hass
import SPEC.HALeanSpec.Definitions.Helpers
import SPEC.HALeanSpec.Definitions.ServiceRegistry
import SPEC.HALeanSpec.Definitions.Text

namespace HALean.Core.EventBus

/--SECONDARY SPEC
A listener that is not in the listener table, and whose number will never be handed out again,
receives nothing more and stays out of the table, whatever operations follow.
-/
def _root_.HALeanSpec.gone_silent : Prop :=
  ∀ (b : Bus) (ops : List (Nat × Op)) (k : Nat) (hg : Gone k b),
    jobCount k (run b ops).deliveries = jobCount k b.deliveries ∧ Gone k (run b ops)

end HALean.Core.EventBus

namespace HALean.Core.EventBus

/--SECONDARY SPEC
Every event bus reached from a new one by any sequence of operations is well formed: listener
numbers in the table were handed out already, no list holds a number twice, and every stored
remove callback names a listener that sits only in the entry for its event type.
-/
def _root_.HALeanSpec.reachable_wf : Prop :=
  ∀ (ops : List (Nat × Op)),
    WF (run Bus.new ops)

end HALean.Core.EventBus

namespace HALean.Core.EventBus

/--SECONDARY SPEC
On a well-formed event bus, successfully unsubscribing a stored handle takes its listener out of
the table for good.
-/
def _root_.HALeanSpec.unsub_gone_wf : Prop :=
  ∀ {b b' : Bus} {id et : String} {k : Nat} (hw : WF b) (hh : b.handles.lookup id = some (et, k)) (hu : unsubOp b id = .ok b'),
    Gone k b'

end HALean.Core.EventBus

namespace HALean.Core.EventBus

/--SECONDARY SPEC
On any event bus reached from a new one, successfully unsubscribing a stored handle takes its
listener out of the table for good, with no further conditions.
-/
def _root_.HALeanSpec.unsub_gone_reachable : Prop :=
  ∀ (ops : List (Nat × Op)) {id et : String} {k : Nat} {b' : Bus} (hh : (run Bus.new ops).handles.lookup id = some (et, k)) (hu : unsubOp (run Bus.new ops) id = .ok b'),
    Gone k b'

end HALean.Core.EventBus
