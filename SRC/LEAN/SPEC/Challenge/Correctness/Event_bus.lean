import Challenge.Definitions.HALeanSpec.SPECS_FOR_HUMANS.Correctness.EventBus

namespace HALeanProofs

/-- Starting from a new event bus, after any sequence of operations, every delivery marked as a one-time delivery goes to a listener at most once, and a listener registered with a top-level `listen_once` receives at most one event of any kind, even when it is removed during delivery, fires its own event type again, or listens to all events. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem once_at_most_once : HALeanSpec.once_at_most_once := sorry

/-- Starting from a new event bus, once a listener has been unsubscribed by a top-level call (its remove callback, the most recent one stored under that id), it receives nothing more and stays out of the listener table, whatever operations follow. (A listener unsubscribed by another listener while an event is being delivered still receives that event, as in Home Assistant.) The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem unsub_silent : HALeanSpec.unsub_silent := sorry

/-- Running the remove callback of listener `k`, in a table without repeated event types, leaves every other listener in the table. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem unsub_keeps_others : HALeanSpec.unsub_keeps_others := sorry

/-- Delivering an event goes through the listeners of its type and then the listeners of all events, except for the event types Home Assistant excludes from "all events" (`homeassistant_close`, `state_reported`), which go only to the listeners of their type. A dispatch goes through that list in order, and firing an event from outside a delivery dispatches it first and then the events queued meanwhile. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem snapshot_match_all : HALeanSpec.snapshot_match_all := sorry

/-- Running the remove callback of a listener whose number was already handed out, which is stored at most once and only under its own event type, in a table without repeated event types, takes it out of the table for good: its number is never handed out again, and it receives no event in any operation that follows. (A listener whose remove callback another listener runs while an event is being delivered still receives that event, as in Home Assistant.) The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem unsub_gone : HALeanSpec.unsub_gone := sorry

/-- Starting from a new event bus, a one-time listener (`listen_once`) that has received its event is out of the listener table for good, whatever operations follow: no listener in the table has its number, and that number is never handed out again. A listener registered with a top-level `listen_once` is out of the table for good as soon as it has received any event. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem once_leaves_table : HALeanSpec.once_leaves_table := sorry

end HALeanProofs
