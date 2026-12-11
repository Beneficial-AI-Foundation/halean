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

/--SECONDARY SPEC
Delivering an event goes through the listeners of its type and then the listeners of all events,
except for the event types Home Assistant excludes from "all events" (`homeassistant_close`,
`state_reported`), which go only to the listeners of their type. A dispatch goes through that list
in order, and firing an event from outside a delivery dispatches it first and then the events
queued meanwhile.
-/
def _root_.HALeanSpec.snapshot_match_all : Prop :=
  (∀ (t : Table) (et : String), et ≠ "homeassistant_close" → et ≠ "state_reported" →
    snapshot t et = t.get et ++ t.get "*") ∧
  (∀ (t : Table) (et : String), et = "homeassistant_close" ∨ et = "state_reported" →
    snapshot t et = t.get et) ∧
  -- bridge (bus model): a dispatch goes through the snapshot, in order
  (∀ (now : Nat) (b : Bus) (q : Queued),
    dispatch now b q = (dispatchLoop now q (b, none) (snapshot b.listeners q.eventType)).1) ∧
  -- bridge (bus model, entry point `async_fire`): a fire from outside a delivery dispatches
  -- its own event first, then the events queued meanwhile
  (∀ (now : Nat) (b : Bus) (f : FireArgs) (ctx : Option Context),
    b.dispatching = false → f.eventType.length ≤ MAX_LENGTH_EVENT_EVENT_TYPE →
    asyncFire now b f ctx = .ok { drain now MAX_QUEUED_EVENT_DISPATCHES
      (dispatch now { b with dispatching := true, queuedCount := 0 } (mkQueued now f ctx))
      with dispatching := false }) ∧
  -- bridge (joined core): a fire when nothing is dispatching delivers in snapshot order
  HALeanSpec.fireInternal_first

/--SECONDARY SPEC
Running the remove callback of a listener whose number was already handed out, which is stored at
most once and only under its own event type, in a table without repeated event types, takes it out
of the table for good: its number is never handed out again, and it receives no event from then on,
whatever operations follow.
-/
def _root_.HALeanSpec.unsub_gone : Prop :=
  ∀ {b : Bus} {et : String} {k : Nat} (_hk : k < b.nextKey)
    (_honly : ∀ p ∈ b.listeners, ∀ x ∈ p.2, x.key = k → p.1 = et)
    (_hnd : (b.listeners.map (·.1)).Nodup)
    (_hone : ((b.listeners.get et).filter fun x => x.key == k).length ≤ 1)
    (later : List (Nat × Op)),
    Gone k (run (asyncRemoveListener b et k) later) ∧
    jobCount k (run (asyncRemoveListener b et k) later).deliveries = jobCount k b.deliveries

end HALean.Core.EventBus
