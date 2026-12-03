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
Nothing that runs without waiting (firing, delivering, listeners, scripts, service calls, starting
or parking tasks, resolving futures) reorders the event loop's queue of ready work: it only adds
to its end, and the main task's remaining work is untouched.
-/
def _root_.HALeanSpec.hass_keeps_ready_queue : Prop :=
  ∀ (n : Nat),
    (∀ now h q, Keeps h (fireInternal n now h q).1) ∧
    (∀ now h qs, Keeps h (fireList n now h qs).1) ∧
    (∀ now q h ev js, Keeps h (dispatchLoop n now q h ev js).1) ∧
    (∀ now h, Keeps h (drain n now h).1) ∧
    (∀ now h job ev, Keeps h (runListener n now h job ev).1) ∧
    (∀ now h job ev, Keeps h (runJob n now h job ev).1) ∧
    (∀ env h as, Keeps h (runActions n env h as).1) ∧
    (∀ env h a, Keeps h (runAction n env h a).1) ∧
    (∀ env h a, Keeps h (callService n env h a).1)

end HALean.Core.Hass

namespace HALean.Core.Hass
open HALean.Core HALean.Core.EventBus

/--PRIMARY SPEC
When the event loop runs the next piece of ready work, the work already waiting behind it stays in
front of everything it adds, so work resumed earlier runs before work queued later.
-/
def _root_.HALeanSpec.runHandle_fifo : Prop :=
  ∀ (n now : Nat) (h : Hass) (x : Handle) (rest : List Handle),
    ∃ added, (runHandle n now { h with ready := rest } x).1.ready = rest ++ added

end HALean.Core.Hass

namespace HALean.Core.Hass
open HALean.Core HALean.Core.EventBus

/--PRIMARY SPEC
When the main task resumes, the work already waiting in the event loop's queue stays in front of
everything it adds.
-/
def _root_.HALeanSpec.resume_main_fifo : Prop :=
  ∀ (n now : Nat) (h : Hass) (rest : List Handle),
    rest <+: (resume n now { h with ready := rest, mainCont := [] } h.mainCont (.ok .none)).1.ready

end HALean.Core.Hass

namespace HALean.Core.Hass
open HALean.Core HALean.Core.EventBus

/--PRIMARY SPEC
When waiting for all work to finish (`async_block_till_done`) returns successfully, no task is
left in Home Assistant's set of pending tasks.
-/
def _root_.HALeanSpec.blockTillDone_no_tasks : Prop :=
  ∀ (now : Nat) (h h' : Hass) (out : Out) (r : Result) (hs : step now h .blockTillDone = (h', out, .ok r)),
    ∀ t ∈ h'.tasks, t.inSet = false

end HALean.Core.Hass
