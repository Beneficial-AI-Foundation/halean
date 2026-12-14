import Challenge.Definitions.HALeanSpec.SPECS_FOR_HUMANS.Correctness.Scheduler

namespace HALeanProofs

/-- When the event loop runs the next piece of ready work, the work already waiting behind it stays in front of everything it adds, so work resumed earlier runs before work queued later. -/
theorem runHandle_fifo : HALeanSpec.runHandle_fifo := sorry

/-- When the main task resumes, the work already waiting in the event loop's queue stays in front of everything it adds. -/
theorem resume_main_fifo : HALeanSpec.resume_main_fifo := sorry

/-- When waiting for all work to finish (`async_block_till_done`) returns successfully, no task is left in Home Assistant's set of pending tasks. -/
theorem blockTillDone_no_tasks : HALeanSpec.blockTillDone_no_tasks := sorry

end HALeanProofs
