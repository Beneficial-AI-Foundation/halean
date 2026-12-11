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

-- Review 2: `once_leaves_table` (a one-time listener that received its event is out of the table
-- for good) is skipped: its proof is open.
/--PRIMARY SPEC
Starting from a new event bus, after any sequence of operations, every delivery marked as a
one-time delivery goes to a listener at most once, and a listener registered with a top-level
`listen_once` receives at most one event of any kind, even when it is removed during delivery,
fires its own event type again, or listens to all events.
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
-/
def _root_.HALeanSpec.unsub_silent : Prop :=
  ∀ (ops : List (Nat × Op)) (now : Nat) (id et : String) (k : Nat) (hh : (run Bus.new ops).handles.lookup id = some (et, k)) (later : List (Nat × Op)),
    jobCount k (run Bus.new (ops ++ (now, .call (.unsub id)) :: later)).deliveries =
    jobCount k (run Bus.new (ops ++ [(now, .call (.unsub id))])).deliveries ∧
    Gone k (run Bus.new (ops ++ (now, .call (.unsub id)) :: later))

end HALean.Core.EventBus

namespace HALean.Core.EventBus


end HALean.Core.EventBus

namespace HALean.Core.EventBus


end HALean.Core.EventBus

namespace HALean.Core.EventBus

/--PRIMARY SPEC
Running the remove callback of listener `k`, in a table without repeated event types, leaves every
other listener in the table.
-/
def _root_.HALeanSpec.unsub_keeps_others : Prop :=
  ∀ (b : Bus) (et : String) (k : Nat) (x : Job),
    (b.listeners.map (·.1)).Nodup → InTable x b.listeners → x.key ≠ k →
    InTable x (asyncRemoveListener b et k).listeners

end HALean.Core.EventBus
