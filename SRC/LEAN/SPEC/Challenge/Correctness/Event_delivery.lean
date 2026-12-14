import Challenge.Definitions.HALeanSpec.SPECS_FOR_HUMANS.Correctness.EventDelivery

namespace HALeanProofs

/-- When no delivery is in progress, a successful state write first delivers its `state_changed` (or `state_reported`) event to every listener present that should get it, exactly once, before anything those listeners cause, as long as the core does not reject the operation. -/
theorem set_delivers_first : HALeanSpec.set_delivers_first := sorry

end HALeanProofs
