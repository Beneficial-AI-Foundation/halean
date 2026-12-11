/-
  Proofs of the specs about: Scheduler. Each one is the theorem that was proved before the
  specs existed (in the files next to this folder), typed by its spec.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.All

namespace HALeanProofs

theorem hass_keeps_ready_queue : HALeanSpec.hass_keeps_ready_queue := by
  delta HALeanSpec.hass_keeps_ready_queue; exact HALean.Core.Hass.keeps

theorem runHandle_fifo : HALeanSpec.runHandle_fifo := by
  delta HALeanSpec.runHandle_fifo; exact HALean.Core.Hass.runHandle_fifo_loop

theorem resume_main_fifo : HALeanSpec.resume_main_fifo := by
  delta HALeanSpec.resume_main_fifo; exact HALean.Core.Hass.resume_main_fifo_loop

theorem blockTillDone_no_tasks : HALeanSpec.blockTillDone_no_tasks := by
  delta HALeanSpec.blockTillDone_no_tasks; exact HALean.Core.Hass.blockTillDone_no_tasks

theorem blockTillDone_returns_idle : HALeanSpec.blockTillDone_returns_idle := by
  delta HALeanSpec.blockTillDone_returns_idle; exact HALean.Core.Hass.blockTillDone_returns_idle_loop

end HALeanProofs
