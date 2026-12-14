/-
  Run modes

  The decision `single`, `restart`, `queued` and `parallel` make when an automation is triggered
  again.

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

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
An automation in `single` mode starts a new run exactly when none of its runs is in progress.
-/
def _root_.HALeanSpec.single_exclusive : Prop :=
  ∀ (m n : Nat),
    (admit .single m n = .start) ↔ n = 0

end HALean.Automation

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
An automation in `restart` mode never refuses a trigger.
-/
def _root_.HALeanSpec.restart_never_rejects : Prop :=
  ∀ (m n : Nat) (why : String),
    admit .restart m n ≠ .reject why

end HALean.Automation

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
An automation in `queued` mode that has runs in progress, but not exactly `max` of them, puts a
new trigger in the queue instead of running it at the same time.
-/
def _root_.HALeanSpec.queued_waits : Prop :=
  ∀ (m n : Nat) (h0 : n ≠ 0) (hm : n ≠ m),
    admit .queued m n = .enqueue

end HALean.Automation
