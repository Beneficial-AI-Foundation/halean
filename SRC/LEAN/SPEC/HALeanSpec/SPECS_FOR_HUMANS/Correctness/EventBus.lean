/-
  Event bus

  Listeners, one-time listeners and unsubscribing on the event bus (`hass.bus`).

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

namespace HALean.Core.EventBus

/--PRIMARY SPEC
Starting from a new event bus, after any sequence of operations, every listener registered to run
only once has received at most one event, even when it is removed during delivery, fires its own
event type again, or listens to all events.
-/
def _root_.HALeanSpec.once_at_most_once : Prop :=
  ∀ (ops : List (Nat × Op)) (k : Nat),
    onceCount k (run Bus.new ops).deliveries ≤ 1

end HALean.Core.EventBus

namespace HALean.Core.EventBus

/--PRIMARY SPEC
Starting from a new event bus, once a listener has been unsubscribed, it receives nothing more and
stays out of the listener table, whatever operations follow.
-/
def _root_.HALeanSpec.unsub_silent : Prop :=
  ∀ (ops : List (Nat × Op)) (now : Nat) (id et : String) (k : Nat) (hh : (run Bus.new ops).handles.lookup id = some (et, k)) (later : List (Nat × Op)),
    jobCount k (run Bus.new (ops ++ (now, .call (.unsub id)) :: later)).deliveries =
    jobCount k (run Bus.new (ops ++ [(now, .call (.unsub id))])).deliveries ∧
    Gone k (run Bus.new (ops ++ (now, .call (.unsub id)) :: later))

end HALean.Core.EventBus

namespace HALean.Core.EventBus

/--PRIMARY SPEC
Running the remove callback of a listener whose number was already handed out, which is stored at
most once and only under its own event type, in a table without repeated event types, takes it out
of the table for good.
-/
def _root_.HALeanSpec.unsub_gone : Prop :=
  ∀ {b : Bus} {et : String} {k : Nat} (hk : k < b.nextKey) (honly : ∀ p ∈ b.listeners, ∀ x ∈ p.2, x.key = k → p.1 = et) (hnd : (b.listeners.map (·.1)).Nodup) (hone : ((b.listeners.get et).filter fun x => x.key == k).length ≤ 1),
    Gone k (asyncRemoveListener b et k)

end HALean.Core.EventBus

namespace HALean.Core.EventBus

/--PRIMARY SPEC
Delivering an event goes through the listeners of its type and then the listeners of all events,
except for the event types Home Assistant excludes from "all events" (`homeassistant_close`,
`state_reported`), which go only to the listeners of their type.
-/
def _root_.HALeanSpec.snapshot_match_all : Prop :=
  (∀ (t : Table) (et : String) (h : et ∉ EVENTS_EXCLUDED_FROM_MATCH_ALL),
    snapshot t et = t.get et ++ t.get MATCH_ALL)
  ∧ (∀ (t : Table) (et : String) (h : et ∈ EVENTS_EXCLUDED_FROM_MATCH_ALL),
    snapshot t et = t.get et)

end HALean.Core.EventBus
