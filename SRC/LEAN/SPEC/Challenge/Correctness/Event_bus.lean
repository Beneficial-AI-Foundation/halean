import Challenge.Definitions.HALeanSpec.SPECS_FOR_HUMANS.Correctness.EventBus

namespace HALeanProofs

/-- Starting from a new event bus, after any sequence of operations, every listener registered to run only once has received at most one event, even when it is removed during delivery, fires its own event type again, or listens to all events. -/
theorem once_at_most_once : HALeanSpec.once_at_most_once := sorry

/-- Starting from a new event bus, once a listener has been unsubscribed, it receives nothing more and stays out of the listener table, whatever operations follow. -/
theorem unsub_silent : HALeanSpec.unsub_silent := sorry

/-- Running the remove callback of a listener whose number was already handed out, which is stored at most once and only under its own event type, in a table without repeated event types, takes it out of the table for good. -/
theorem unsub_gone : HALeanSpec.unsub_gone := sorry

/-- Delivering an event goes through the listeners of its type and then the listeners of all events, except for the event types Home Assistant excludes from "all events" (`homeassistant_close`, `state_reported`), which go only to the listeners of their type. -/
theorem snapshot_match_all : HALeanSpec.snapshot_match_all := sorry

end HALeanProofs
