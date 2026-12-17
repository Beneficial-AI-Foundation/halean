/-
  Scheduler

  The joined core's event loop: the queue of ready work and pending tasks.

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

namespace HALean.Core.Hass
open HALean.Core HALean.Core.EventBus

/--PRIMARY SPEC
When the event loop takes the next piece of ready work from the front of its queue (other than the
main task's step, which `resume_main_fifo` covers) and runs it, the work already waiting behind it
stays in front of everything it adds, so work resumed earlier runs before work queued later.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.runHandle_fifo : Prop :=
  ∀ (n now : Nat) (h : Hass) (acc : Out) (x : Handle) (rest : List Handle),
    h.ready = x :: rest → x ≠ .step 0 →
    ∃ h1 acc1 added, h1.ready = rest ++ added ∧ runLoop (n + 1) now h acc = runLoop n now h1 acc1

end HALean.Core.Hass

namespace HALean.Core.Hass
open HALean.Core HALean.Core.EventBus

/--PRIMARY SPEC
When the event loop's next piece of ready work is the main task's step, the work already waiting
behind it stays in front of everything it adds: either the loop goes on with the main task parked
again behind that work, or the main task finishes and the work behind it is still queued.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.resume_main_fifo : Prop :=
  (∀ (n now : Nat) (h : Hass) (acc : Out) (rest : List Handle),
    h.ready = .step 0 :: rest →
    -- the main task suspends again: the loop goes on with it parked behind the waiting work
    (∃ w k added, (resume FUEL now { h with ready := rest, mainCont := [] } h.mainCont (.ok .none)).2.2 = .susp w k ∧
        (parkMain (resume FUEL now { h with ready := rest, mainCont := [] } h.mainCont (.ok .none)).1 w k).ready
          = rest ++ added ∧
        runLoop (n + 1) now h acc =
          runLoop n now (parkMain (resume FUEL now { h with ready := rest, mainCont := [] } h.mainCont (.ok .none)).1 w k)
            ((resume FUEL now { h with ready := rest, mainCont := [] } h.mainCont (.ok .none)).2.1.reverse ++ acc)) ∨
    -- or it finishes: the loop returns its state at once, the waiting work still queued
    ((∀ w k, (resume FUEL now { h with ready := rest, mainCont := [] } h.mainCont (.ok .none)).2.2 ≠ .susp w k) ∧
      (∀ m, (runLoop (m + 1) now h acc).1 = (resume FUEL now { h with ready := rest, mainCont := [] } h.mainCont (.ok .none)).1) ∧
      rest <+: (resume FUEL now { h with ready := rest, mainCont := [] } h.mainCont (.ok .none)).1.ready))
  -- "parked": `parkMain` keeps the main task's frames and queues its step, or adds it to the
  -- waiters of the future it awaits
  ∧ ParkMainParks parkMain

end HALean.Core.Hass

namespace HALean.Core.Hass
open HALean.Core HALean.Core.EventBus

-- Review 2: `blockTillDone_all_done` (every listed task finished and was removed) is not stated:
-- as proposed it is false when two task records share an id.
/--PRIMARY SPEC
When waiting for all work to finish (`async_block_till_done`) returns successfully, no task is
left in Home Assistant's set of pending tasks (`hass._tasks`). The model has no cancelled tasks,
background tasks or calling task in that set, which upstream's loop skips. This says the set is
empty; it does not by itself say that every task ran to completion. This is about the Lean model of the event loop; that Home Assistant's own
`hass._tasks` behaves the same is checked by tests only.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.blockTillDone_no_tasks : Prop :=
  ∀ (now : Nat) (h h' : Hass) (out : Out) (r : Result) (hs : step now h .blockTillDone = (h', out, .ok r)),
    ∀ t ∈ h'.tasks, t.inSet = false

end HALean.Core.Hass

namespace HALean.Core.Hass
open HALean.Core HALean.Core.EventBus

/--PRIMARY SPEC
With no task and nothing ready to run, waiting for all work to finish (`async_block_till_done`)
returns successfully.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.blockTillDone_returns_idle : Prop :=
  ∀ (now : Nat) (h : Hass), h.tasks = [] → h.ready = [] →
    ∃ h' out r, step now h .blockTillDone = (h', out, .ok r)

end HALean.Core.Hass
