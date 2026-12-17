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
import SPEC.HALeanSpec.SECONDARY_SPECS.EventDelivery

namespace HALean.Core.EventBus

/--PRIMARY SPEC
Starting from a new event bus, after any sequence of operations, every delivery marked as a
one-time delivery goes to a listener at most once, and a listener registered with a top-level
`listen_once` receives at most one event of any kind, even when it is removed during delivery,
fires its own event type again, or listens to all events.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.once_at_most_once : Prop :=
  (∀ (ops : List (Nat × Op)) (k : Nat),
    onceCount k (run Bus.new ops).deliveries ≤ 1)
  -- a listener registered by a top-level `listen_once` receives at most one event
  ∧ (∀ (ops : List (Nat × Op)) (now : Nat) (id et : String) (react : List Reaction) (rt : Option Nat)
      (later : List (Nat × Op)),
      jobCount (run Bus.new ops).nextKey
        (run Bus.new (ops ++ (now, .call (.listen id et true none none react rt)) :: later)).deliveries ≤ 1)

end HALean.Core.EventBus

namespace HALean.Core.EventBus

/--PRIMARY SPEC
Starting from a new event bus, once a listener has been unsubscribed by a top-level call (its
remove callback, the most recent one stored under that id), it receives nothing more and stays out
of the listener table, whatever operations follow. (A listener unsubscribed by another listener
while an event is being delivered still receives that event, as in Home Assistant.)
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.unsub_silent : Prop :=
  ∀ (ops : List (Nat × Op)) (now : Nat) (id et : String) (k : Nat) (hh : (run Bus.new ops).handles.lookup id = some (et, k)) (later : List (Nat × Op)),
    jobCount k (run Bus.new (ops ++ (now, .call (.unsub id)) :: later)).deliveries =
    jobCount k (run Bus.new (ops ++ [(now, .call (.unsub id))])).deliveries ∧
    Gone k (run Bus.new (ops ++ (now, .call (.unsub id)) :: later))

end HALean.Core.EventBus

namespace HALean.Core.EventBus

/--PRIMARY SPEC
Running the remove callback of listener `k`, in a table without repeated event types, leaves every
other listener in the table.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.unsub_keeps_others : Prop :=
  ∀ (b : Bus) (et : String) (k : Nat) (x : Job),
    (b.listeners.map (·.1)).Nodup → InTable x b.listeners → x.key ≠ k →
    InTable x (asyncRemoveListener b et k).listeners

end HALean.Core.EventBus

namespace HALean.Core.EventBus

/--PRIMARY SPEC
Delivering an event goes through the listeners of its type and then the listeners of all events,
except for the event types Home Assistant excludes from "all events" (`homeassistant_close`,
`state_reported`), which go only to the listeners of their type. A dispatch goes through that list
in order, and firing an event from outside a delivery dispatches it first and then the events
queued meanwhile.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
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
  HALeanSpec.fireInternal_first ∧
  -- a bus dispatch delivers to exactly the deliverable snapshot listeners, in order, one event
  -- (`deliveries` is newest first)
  (∀ (now : Nat) (b : Bus) (q : Queued),
    (dispatch now b q).deliveries =
      ((HALean.Core.Hass.deliverable q.data b.onceRemoved (snapshot b.listeners q.eventType)).map
        (fun j => ({ job := j.key, once := j.once, listener := j.listener,
                     event := (makeEvent b q).2 } : Delivery))).reverse ++ b.deliveries) ∧
  -- a fire from outside a delivery dispatches every event queued meanwhile
  (∀ (now : Nat) (b b' : Bus) (f : FireArgs) (ctx : Option Context),
    b.dispatching = false → b.queue = [] → asyncFire now b f ctx = .ok b' → b'.queue = [])

end HALean.Core.EventBus

namespace HALean.Core.EventBus

/--PRIMARY SPEC
Running the remove callback of a listener whose number was already handed out, which is stored at
most once and only under its own event type, in a table without repeated event types, takes it out
of the table for good: its number is never handed out again, and it receives no event in any
operation that follows. (A listener whose remove callback another listener runs while an event is
being delivered still receives that event, as in Home Assistant.)
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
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

namespace HALean.Core.EventBus

/--PRIMARY SPEC
Starting from a new event bus, a one-time listener (`listen_once`) that has received its event is
out of the listener table for good, whatever operations follow: no listener in the table has its
number, and that number is never handed out again. A listener registered with a top-level
`listen_once` is out of the table for good as soon as it has received any event.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.once_leaves_table : Prop :=
  (∀ (ops : List (Nat × Op)) (k : Nat),
    (∃ d ∈ (run Bus.new ops).deliveries, d.job = k ∧ d.once = true) → Gone k (run Bus.new ops))
  -- a listener registered by a top-level `listen_once`, by its number
  ∧ (∀ (ops : List (Nat × Op)) (now : Nat) (id et : String) (react : List Reaction) (rt : Option Nat)
      (later : List (Nat × Op)),
      0 < jobCount (run Bus.new ops).nextKey
        (run Bus.new (ops ++ (now, .call (.listen id et true none none react rt)) :: later)).deliveries →
      Gone (run Bus.new ops).nextKey
        (run Bus.new (ops ++ (now, .call (.listen id et true none none react rt)) :: later)))

end HALean.Core.EventBus
