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
