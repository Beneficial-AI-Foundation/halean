/-
  Primary specs: Correctness / ConfigValidation.
  Statements only; the proofs are in `HALeanProofs` (theorem of the same name
  without `_spec`).
-/
import HALean.Core.Schema

namespace HALean.Core
open HALean.Template

/-- PRIMARY SPEC The "must be one of these" check on a configuration value accepts a value exactly when it equals one of the allowed items (with the same idea of equality as Home Assistant's own code, under which for example the value true counts as equal to the number 1), and it hands the value back unchanged. -/
def checkIn_ok_iff_spec : Prop :=
  ∀ (c : List Value) (v w : Value),
    checkIn c v = .ok w ↔ (c.any (pyEq v ·) = true ∧ w = v)

/-- PRIMARY SPEC When a "between" check on a configuration value has at least one bound and accepts a value, the value is a number inside the bounds (counting the limits as inside or outside as configured) and is handed back unchanged. -/
def checkRange_ok_spec : Prop :=
  ∀ (mn mx : Option Value) (minIncl maxIncl : Bool) (v w : Value) (hb : mn.isSome ∨ mx.isSome) (h : checkRange mn mx minIncl maxIncl v = .ok w),
    w = v ∧ ∃ x, v.num? = some x ∧ rangeOk mn mx minIncl maxIncl x = true

/-- PRIMARY SPEC A "between" check with at least one bound refuses any value that is not a number, with the error "invalid value or type". -/
def checkRange_not_number_spec : Prop :=
  ∀ (mn mx : Option Value) (minIncl maxIncl : Bool) (v : Value) (hb : mn.isSome ∨ mx.isSome) (hv : v.num? = none),
    checkRange mn mx minIncl maxIncl v = .error (inv "invalid value or type")

/-- PRIMARY SPEC When the network port check accepts a value, the result is a whole number from 1 to 65535. -/
def checkPort_range_spec : Prop :=
  ∀ (v w : Value) (h : checkPort v = .ok w),
    ∃ i, w = .int i ∧ 1 ≤ i ∧ i ≤ 65535

/-- PRIMARY SPEC When the "convert to a whole number" check accepts a value, the result is a whole number. -/
def checkCoerce_int_spec : Prop :=
  ∀ (v w : Value) (h : checkCoerce .int v = .ok w),
    ∃ i, w = .int i

/-- PRIMARY SPEC The "make it a list" step on a configuration value always produces a list, whatever value it is given. -/
def ensureList_is_list_spec : Prop :=
  ∀ (v : Value),
    ∃ xs, ensureList v = .list xs

end HALean.Core
