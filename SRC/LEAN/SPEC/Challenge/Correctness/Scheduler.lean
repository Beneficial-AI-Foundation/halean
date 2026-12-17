import Challenge.Definitions.HALeanSpec.SPECS_FOR_HUMANS.Correctness.Scheduler

namespace HALeanProofs

/-- When the event loop takes the next piece of ready work from the front of its queue (other than the main task's step, which `resume_main_fifo` covers) and runs it, the work already waiting behind it stays in front of everything it adds, so work resumed earlier runs before work queued later. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem runHandle_fifo : HALeanSpec.runHandle_fifo := sorry

/-- When the event loop's next piece of ready work is the main task's step, the work already waiting behind it stays in front of everything it adds: either the loop goes on with the main task parked again behind that work, or the main task finishes and the work behind it is still queued. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem resume_main_fifo : HALeanSpec.resume_main_fifo := sorry

/-- When waiting for all work to finish (`async_block_till_done`) returns successfully, no task is left in Home Assistant's set of pending tasks (`hass._tasks`). The model has no cancelled tasks, background tasks or calling task in that set, which upstream's loop skips. This says the set is empty; it does not by itself say that every task ran to completion. This is about the Lean model of the event loop; that Home Assistant's own `hass._tasks` behaves the same is checked by tests only. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem blockTillDone_no_tasks : HALeanSpec.blockTillDone_no_tasks := sorry

/-- With no task and nothing ready to run, waiting for all work to finish (`async_block_till_done`) returns successfully. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem blockTillDone_returns_idle : HALeanSpec.blockTillDone_returns_idle := sorry

end HALeanProofs
