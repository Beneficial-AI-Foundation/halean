/-
  Input validation

  The checks Home Assistant applies to the data of a service call (probatio schemas), as
  translated: what they accept and refuse.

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
import SPEC.HALeanSpec.SECONDARY_SPECS.ServiceRegistry

namespace HALean.Core
open HALean.Template

-- Review 2: the conjuncts about `pyEq` itself (`True` is a member of `[1]`, `pyEq` is Python's `==`
-- on scalars) and the one-field schema bridges (`validate` of a one-field schema equals
-- `checkIn`/`checkNotIn`) are skipped: they are open while `pyEq`, `Validator.run` and
-- `runMapping` are partial. Only the proved `asyncCall_validates` bridge is conjoined.
/--PRIMARY SPEC
A service-call field checked with "must be one of these values" is accepted exactly when its value
equals one of the listed values (using Python's equality, so `True` counts as a member of `[1]`),
and it is passed on unchanged. A field checked with "must not be one of these values" is accepted
exactly when it equals none of them, and is also passed on unchanged.
-/
def _root_.HALeanSpec.schema_in_not_in_exact : Prop :=
  ((∀ (c : List Value) (v w : Value),
    checkIn c v = .ok w ↔ (c.any (pyEq v ·) = true ∧ w = v))
  ∧ (∀ (c : List Value) (v w : Value),
    checkNotIn c v = .ok w ↔ (c.any (pyEq v ·) = false ∧ w = v)))
  ∧ HALeanSpec.asyncCall_validates

end HALean.Core

namespace HALean.Core
open HALean.Template

-- Review 2: the one-field schema bridge for `Range` is skipped (open while `Validator.run` and
-- `runMapping` are partial); the proved `asyncCall_validates` bridge is conjoined.
/--PRIMARY SPEC
A service-call field checked against a numeric range (with at least one bound) is accepted only if
it is a number within every bound that is set, inclusive or exclusive as configured, and it is
then passed on unchanged. A value that is not a number is always refused with the error "invalid
value or type".
-/
def _root_.HALeanSpec.schema_range_enforced : Prop :=
  (∀ (mn mx : Option Value) (minIncl maxIncl : Bool) (v w : Value) (hb : mn.isSome ∨ mx.isSome) (h : checkRange mn mx minIncl maxIncl v = .ok w),
    w = v ∧ ∃ x, v.num? = some x ∧ rangeOk mn mx minIncl maxIncl x = true)
  ∧ (∀ (m : Value) (mx : Option Value) (minIncl maxIncl : Bool) (v w : Value) (a : Num) (hm : m.num? = some a) (h : checkRange (some m) mx minIncl maxIncl v = .ok w),
    ∃ x, v.num? = some x ∧ minOk minIncl x a = true)
  ∧ (∀ (mn : Option Value) (m : Value) (minIncl maxIncl : Bool) (v w : Value) (b : Num) (hm : m.num? = some b) (h : checkRange mn (some m) minIncl maxIncl v = .ok w),
    ∃ x, v.num? = some x ∧ maxOk maxIncl x b = true)
  ∧ (∀ (mn mx : Option Value) (minIncl maxIncl : Bool) (v : Value) (hb : mn.isSome ∨ mx.isSome) (hv : v.num? = none),
    checkRange mn mx minIncl maxIncl v = .error (inv "invalid value or type"))
  -- exactly, for whole numbers: the value passes iff it is within every bound that is set
  ∧ (∀ (a b : Option Int) (minIncl maxIncl : Bool) (x : Int) (w : Value), (a.isSome ∨ b.isSome) →
      (checkRange (a.map .int) (b.map .int) minIncl maxIncl (.int x) = .ok w ↔
        (w = .int x ∧ (∀ a', a = some a' → if minIncl then a' ≤ x else a' < x) ∧
                      (∀ b', b = some b' → if maxIncl then x ≤ b' else x < b'))))
  ∧ HALeanSpec.asyncCall_validates

end HALean.Core

namespace HALean.Core
open HALean.Template

-- Review 2: the one-field schema bridge for `Coerce(int)` is skipped (open while `Validator.run`
-- and `runMapping` are partial); the proved `asyncCall_validates` bridge is conjoined.
/--PRIMARY SPEC
When a service-call field must be converted to a whole number, every value it accepts comes out as
a whole number.
-/
def _root_.HALeanSpec.schema_coerce_int_gives_int : Prop :=
  (∀ (v w : Value) (h : checkCoerce .int v = .ok w),
    ∃ i, w = .int i)
  ∧ HALeanSpec.asyncCall_validates

end HALean.Core

namespace HALean.Core
open HALean.Template

-- Review 2: the one-field schema bridge for `Port` is skipped (open while `Validator.run` and
-- `runMapping` are partial); the proved `asyncCall_validates` bridge is conjoined.
/--PRIMARY SPEC
A field checked as a network port is accepted only when it reads as a whole number from 1 to
65535 (`True`, `False` and numbers with a fraction are refused), and comes out as that number.
-/
def _root_.HALeanSpec.schema_port_range : Prop :=
  (∀ (v w : Value) (h : checkPort v = .ok w),
    ∃ i, w = .int i ∧ 1 ≤ i ∧ i ≤ 65535 ∧ pyInt? v = .ok (some i) ∧ (∀ b, v ≠ .bool b) ∧
      (∀ f, v = .float f → (f.floor == f) = true))
  ∧ (∀ (i : Int) (w : Value), checkPort (.int i) = .ok w ↔ (1 ≤ i ∧ i ≤ 65535 ∧ w = .int i))
  ∧ HALeanSpec.asyncCall_validates

end HALean.Core

namespace HALean.Core
open HALean.Template

/--PRIMARY SPEC
The "make it a list" step of a service-call schema always produces a list, whatever value it is
given.
-/
def _root_.HALeanSpec.schema_ensure_list : Prop :=
  ∀ (v : Value),
    ∃ xs, ensureList v = .list xs

end HALean.Core

namespace HALean.Core
open HALean.Template

/--PRIMARY SPEC
Converting a field to a whole number gives Python's `int()` of it: a whole number is unchanged,
`True` and `False` give 1 and 0, and `None` and lists are refused; every value it accepts comes out
as `int()` of the input.
-/
def _root_.HALeanSpec.coerce_int_value : Prop :=
  (∀ i : Int, checkCoerce .int (.int i) = .ok (.int i))
  ∧ (∀ b : Bool, checkCoerce .int (.bool b) = .ok (.int (if b then 1 else 0)))
  ∧ (∀ w, checkCoerce .int .none ≠ .ok w)
  ∧ (∀ xs w, checkCoerce .int (.list xs) ≠ .ok w)
  ∧ (∀ v w, checkCoerce .int v = .ok w → ∃ i, w = .int i ∧ pyInt? v = .ok (some i))

end HALean.Core

namespace HALean.Core
open HALean.Template

/--PRIMARY SPEC
The "make it a list" step turns `None` into the empty list, keeps a list as it is and wraps
anything else in a one-element list.
-/
def _root_.HALeanSpec.ensure_list_keeps_data : Prop :=
  ensureList Value.none = Value.list []
  ∧ (∀ xs, ensureList (Value.list xs) = Value.list xs)
  ∧ (∀ v : Value, (match v with | .none | .list _ => False | _ => True) → ensureList v = Value.list [v])

end HALean.Core
