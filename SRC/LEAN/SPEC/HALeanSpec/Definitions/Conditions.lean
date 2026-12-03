/-
  Conditions: the negation of a condition result.

  Definitions used only to state specs (moved here from the proof files, with
  their names and namespaces unchanged, so the proofs and the specs share them).
-/
import CODE.HALean.Automation.Condition

namespace HALean.Automation
open Lean

/-- Negating a checker's outcome: booleans flip, errors stay. -/
def CondResult.negate : CondResult → CondResult
  | .ok (some b) => .ok (some (!b))
  | r => r

end HALean.Automation
