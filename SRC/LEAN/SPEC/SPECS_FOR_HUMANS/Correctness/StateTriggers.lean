/-
  Primary specs: Correctness / StateTriggers.
  Statements only; the proofs are in `HALeanProofs` (theorem of the same name
  without `_spec`).
-/
import HALean.Automation.Engine

open Lean

namespace HALean.Automation

/-- PRIMARY SPEC A state trigger that does not restrict which states count (no list of wanted values) matches every state value. -/
def match_all_spec : Prop :=
  ∀ (v : Json),
    StateMatch.matches {} v = true

/-- PRIMARY SPEC For a state trigger with a list of values, the "not" form of the list matches exactly the values that the plain form of the same list does not match. -/
def match_invert_spec : Prop :=
  ∀ (vs : List Json) (v : Json),
    StateMatch.matches { values := some vs, invert := true } v
      = !StateMatch.matches { values := some vs, invert := false } v

end HALean.Automation
