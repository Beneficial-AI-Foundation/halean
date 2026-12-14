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

namespace HALean.Core
open HALean.Template

/--PRIMARY SPEC
A service-call field checked with "must be one of these values" is accepted exactly when its value
equals one of the listed values (using Python's equality, so `True` counts as a member of `[1]`),
and it is passed on unchanged. A field checked with "must not be one of these values" is accepted
exactly when it equals none of them, and is also passed on unchanged.
-/
def _root_.HALeanSpec.schema_in_not_in_exact : Prop :=
  (∀ (c : List Value) (v w : Value),
    checkIn c v = .ok w ↔ (c.any (pyEq v ·) = true ∧ w = v))
  ∧ (∀ (c : List Value) (v w : Value),
    checkNotIn c v = .ok w ↔ (c.any (pyEq v ·) = false ∧ w = v))

end HALean.Core

namespace HALean.Core
open HALean.Template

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

end HALean.Core

namespace HALean.Core
open HALean.Template

/--PRIMARY SPEC
When a service-call field must be converted to a whole number, every value it accepts comes out as
a whole number.
-/
def _root_.HALeanSpec.schema_coerce_int_gives_int : Prop :=
  ∀ (v w : Value) (h : checkCoerce .int v = .ok w),
    ∃ i, w = .int i

end HALean.Core

namespace HALean.Core
open HALean.Template

/--PRIMARY SPEC
A field checked as a network port is accepted only as a whole number from 1 to 65535.
-/
def _root_.HALeanSpec.schema_port_range : Prop :=
  ∀ (v w : Value) (h : checkPort v = .ok w),
    ∃ i, w = .int i ∧ 1 ≤ i ∧ i ≤ 65535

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
