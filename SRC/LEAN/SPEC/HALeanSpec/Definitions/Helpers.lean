/-
  Helper entities: the predicates the helper specs are stated with.

  Definitions used only to state specs (moved here from the proof files, with
  their names and namespaces unchanged, so the proofs and the specs share them).
-/
import CODE.HALean.Helpers.Component

namespace HALean.Helpers
namespace InputNumber
open HALean.Core HALean.Template

/-- Never strictly outside `[min, max]`. -/
def Entity.Bounded (e : Entity) : Prop := ¬ (e.value < e.cfg.min) ∧ ¬ (e.value > e.cfg.max)

end InputNumber
end HALean.Helpers

namespace HALean.Helpers
namespace InputSelect
open HALean.Core HALean.Template

/-- The current option is one of the options. -/
def Entity.Valid (e : Entity) : Prop := e.current ∈ e.options

end InputSelect
end HALean.Helpers

namespace HALean.Helpers
namespace Counter
open HALean.Core HALean.Template

/-- Within the bounds that are set (when `minimum ≤ maximum`). -/
def Entity.InBounds (e : Entity) : Prop :=
  (∀ m, e.cfg.minimum = some m → m ≤ e.value) ∧ (∀ M, e.cfg.maximum = some M → e.value ≤ M)

end Counter
end HALean.Helpers

namespace HALean.Helpers
namespace Counter
open HALean.Core HALean.Template

/-- The bounds are consistent. -/
def Config.Consistent (c : Config) : Prop := ∀ m M, c.minimum = some m → c.maximum = some M → m ≤ M

end Counter
end HALean.Helpers

namespace HALean.Helpers
namespace InputSelect
open HALean.Core HALean.Template

/-- What a selection service does with the result of one selection method: the new entity and
its state written when it succeeds, the entity unchanged, nothing written and the error raised
when it fails. -/
abbrev _root_.HALeanSpec.selectOutcome (r : Except HALean.Helpers.PyErr Entity) (e : Entity) :
    Entity × List Effect × Option HALean.Helpers.PyErr :=
  match r with
  | .ok e' => (e', [.write e'.entityId e'.state e'.attrs false], none)
  | .error err => (e, [], some err)

end InputSelect

namespace Timer
open HALean.Core HALean.Template

/-- At rest: idle, nothing scheduled, no remaining time, no end time, its configured duration. -/
def _root_.HALeanSpec.TimerAtRest (e : Entity) : Prop :=
  e.state = .idle ∧ e.scheduled = false ∧ e.remaining = none ∧ e.end_ = none ∧
    e.running = e.cfg.duration

/-- The timer invariant: an idle timer is at rest, and a scheduled callback belongs to an active
timer with an end time. -/
def _root_.HALeanSpec.TimerInv (e : Entity) : Prop :=
  (e.state = .idle → HALeanSpec.TimerAtRest e) ∧
    (e.scheduled = true → e.state = .active ∧ e.end_.isSome)

end Timer
end HALean.Helpers
