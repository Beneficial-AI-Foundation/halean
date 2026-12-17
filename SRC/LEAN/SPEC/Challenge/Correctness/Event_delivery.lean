import Challenge.Definitions.HALeanSpec.SPECS_FOR_HUMANS.Correctness.EventDelivery

namespace HALeanProofs

/-- When no delivery is in progress, a successful state write, with a context given, inherited or made for it, first delivers its `state_changed` (or `state_reported`) event, with that context, origin LOCAL and the write's time, to every listener present that should get it, once each in that first round, before any other event is delivered, as long as the core does not reject the operation. (This is about deliveries only: a listener's own actions, such as a service call it makes, can run, and its errors can be logged, before the next listener receives the event; the events they fire wait in the bus's queue, and a coroutine listener's steps after it first suspends run later, in its task.) The driver's `set` operation is that action at the core's fuel. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem set_delivers_first : HALeanSpec.set_delivers_first := sorry

end HALeanProofs
