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
The schema check "must be one of these values" (probatio `In`) accepts a value exactly when HALean's
model of Python equality finds it equal to one of the listed values, and passes it on unchanged;
"must not be one of these values" (`NotIn`) accepts exactly when it equals none of them, also
unchanged. `async_call` runs the handler on what the service's schema returns, and refuses the call
with `MultipleInvalid` when the schema finds the data invalid (data outside the model, such as text
outside ASCII for a check that reads text, is refused as `unsupported` instead; that case is not
covered here). That a schema applies these checks to its fields, and that the equality makes `True`
a member of `[1]`, is tested, not proved.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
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
it is a number within every bound that is set, inclusive or exclusive as configured, and it is then
passed on unchanged. A value that is not a number is always refused with the error "invalid value or
type". For whole-number bounds and a whole-number value, for a float minimum and a float value, and
for a whole-number maximum and a finite float value, acceptance is exactly the comparison (a float
is compared by its exact value); the same holds for a float maximum, a whole-number minimum with a
float value, and a float bound with a whole-number value (finite floats in mixed comparisons), and
with two bounds each is checked as if it were alone. `async_call` runs the handler on what the
service's schema returns; that the schema applies this check to the field is tested, not proved.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.schema_range_enforced : Prop :=
  (((∀ (mn mx : Option Value) (minIncl maxIncl : Bool) (v w : Value) (hb : mn.isSome ∨ mx.isSome) (h : checkRange mn mx minIncl maxIncl v = .ok w),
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
   ∧ HALeanSpec.asyncCall_validates)
  -- a float bound and a float value: the IEEE comparisons, inclusive or exclusive as configured
  ∧ (∀ (a x : Float) (mi ma : Bool) (w : Value),
      checkRange (some (.float a)) none mi ma (.float x) = .ok w ↔
        (w = .float x ∧ (if mi then (a < x ∨ (x == a) = true) else a < x)))
  -- an int bound and a finite float value: the exact value `±num/den` of the float
  ∧ (∀ (b : Int) (x : Float) (mi ma : Bool) (w : Value), Float.isFinite' x = true →
      (checkRange none (some (.int b)) mi ma (.float x) = .ok w ↔
        (w = .float x ∧
          let fl : Int := if (floatFrac x).1 then -((floatFrac x).2.1 : Int) else (floatFrac x).2.1
          if ma then fl ≤ b * (floatFrac x).2.2 else fl < b * (floatFrac x).2.2))))
  -- a float maximum and a float value: the IEEE comparison
  ∧ (∀ (b x : Float) (mi ma : Bool) (w : Value),
      checkRange none (some (.float b)) mi ma (.float x) = .ok w ↔
        (w = .float x ∧ (if ma then (x < b ∨ (b == x) = true) else x < b)))
  -- a whole-number minimum and a finite float value: the exact value `±num/den` of the float
  ∧ (∀ (a : Int) (x : Float) (mi ma : Bool) (w : Value), Float.isFinite' x = true →
      (checkRange (some (.int a)) none mi ma (.float x) = .ok w ↔
        (w = .float x ∧
          let fl : Int := if (floatFrac x).1 then -((floatFrac x).2.1 : Int) else (floatFrac x).2.1
          if mi then a * (floatFrac x).2.2 ≤ fl else a * (floatFrac x).2.2 < fl)))
  -- a finite float minimum or maximum and a whole-number value: the exact value of the bound
  ∧ (∀ (a : Float) (x : Int) (mi ma : Bool) (w : Value), Float.isFinite' a = true →
      (checkRange (some (.float a)) none mi ma (.int x) = .ok w ↔
        (w = .int x ∧
          let fl : Int := if (floatFrac a).1 then -((floatFrac a).2.1 : Int) else (floatFrac a).2.1
          if mi then fl ≤ x * (floatFrac a).2.2 else fl < x * (floatFrac a).2.2)))
  ∧ (∀ (b : Float) (x : Int) (mi ma : Bool) (w : Value), Float.isFinite' b = true →
      (checkRange none (some (.float b)) mi ma (.int x) = .ok w ↔
        (w = .int x ∧
          let fl : Int := if (floatFrac b).1 then -((floatFrac b).2.1 : Int) else (floatFrac b).2.1
          if ma then x * (floatFrac b).2.2 ≤ fl else x * (floatFrac b).2.2 < fl)))
  -- two bounds: each bound is checked as if it were alone
  ∧ (∀ (m M : Value) (mi ma : Bool) (v w : Value),
      checkRange (some m) (some M) mi ma v = .ok w ↔
        (checkRange (some m) none mi ma v = .ok w ∧ checkRange none (some M) mi ma v = .ok w))

end HALean.Core

namespace HALean.Core
open HALean.Template

-- Review 2: the one-field schema bridge for `Coerce(int)` is skipped (open while `Validator.run`
-- and `runMapping` are partial); the proved `asyncCall_validates` bridge is conjoined.
/--PRIMARY SPEC
The conversion to a whole number (`Coerce(int)`) gives a whole number for every value it accepts,
and `async_call` runs the handler on what the service's schema returns. That the schema runs this
conversion on the field is tested, not proved.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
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
A field checked as a network port is accepted only when it reads as a whole number from 1 to 65535
(`True`, `False` and numbers with a fraction are refused), and comes out as that number: text is
read by Python's `int()` grammar, and a float comes out as its exact value. `async_call` runs the
handler on what the service's schema returns; that the schema applies this check to the field is
tested, not proved.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.schema_port_range : Prop :=
  (((∀ (v w : Value) (h : checkPort v = .ok w),
     ∃ i, w = .int i ∧ 1 ≤ i ∧ i ≤ 65535 ∧ pyInt? v = .ok (some i) ∧ (∀ b, v ≠ .bool b) ∧
       (∀ f, v = .float f → (f.floor == f) = true))
   ∧ (∀ (i : Int) (w : Value), checkPort (.int i) = .ok w ↔ (1 ≤ i ∧ i ≤ 65535 ∧ w = .int i))
   ∧ HALeanSpec.asyncCall_validates)
  -- text: accepted only when it reads as a whole number by Python's `int()` grammar
  ∧ (∀ (s : String) (w : Value), checkPort (.str s) = .ok w → ∃ i, w = .int i ∧ PyIntSpec s.toList i)
  -- a float: comes out as its exact value (truncation of `±num/den`)
  ∧ (∀ (f : Float) (w : Value), checkPort (.float f) = .ok w →
      ∃ q : Nat, w = .int (if (floatFrac f).1 then -(q : Int) else q) ∧
        q * (floatFrac f).2.2 ≤ (floatFrac f).2.1 ∧ (floatFrac f).2.1 < (q + 1) * (floatFrac f).2.2))
  -- nothing but a whole number, a float or text is ever accepted (`int()` of None, a list or a dict raises)
  ∧ (∀ (v w : Value), checkPort v = .ok w → (∃ i, v = .int i) ∨ (∃ f, v = .float f) ∨ (∃ s, v = .str s))

end HALean.Core

namespace HALean.Core
open HALean.Template

/--PRIMARY SPEC
The "make it a list" step of a service-call schema always produces a list, whatever value it is
given.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.schema_ensure_list : Prop :=
  ∀ (v : Value),
    ∃ xs, ensureList v = .list xs

end HALean.Core

namespace HALean.Core
open HALean.Template

/--PRIMARY SPEC
Converting a field to a whole number gives Python's `int()` of it: a whole number is unchanged,
`True` and `False` give 1 and 0, `None` and lists are refused, text is read by Python's `int()`
grammar (whitespace, a sign, digits with single underscores; at most 4,300 digits), and a float is
truncated toward zero (NaN and infinities are refused). Text that contains a character outside
ASCII, or a vertical tab, a form feed or one of the `\x1c`-`\x1f` separators, is outside the model
and is refused as unsupported; dictionaries and other values are refused.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.coerce_int_value : Prop :=
  (((∀ i : Int, checkCoerce .int (.int i) = .ok (.int i))
   ∧ (∀ b : Bool, checkCoerce .int (.bool b) = .ok (.int (if b then 1 else 0)))
   ∧ (∀ w, checkCoerce .int .none ≠ .ok w)
   ∧ (∀ xs w, checkCoerce .int (.list xs) ≠ .ok w)
   ∧ (∀ v w, checkCoerce .int v = .ok w → ∃ i, w = .int i ∧ pyInt? v = .ok (some i)))
  -- accepted exactly when `int()` gives a number
  ∧ (∀ (v w : Value), checkCoerce .int v = .ok w ↔ ∃ i, w = .int i ∧ pyInt? v = .ok (some i))
  -- text: Python's `int()` grammar, both ways (for text the model handles, up to 4300 digits)
  ∧ (∀ (s : String) (w : Value), checkCoerce .int (.str s) = .ok w → ∃ n, w = .int n ∧ PyIntSpec s.toList n)
  ∧ (∀ (s : String) (n : Int), safeValue (.str s) = true → (s.toList.filter Char.isDigit).length ≤ 4300 →
      PyIntSpec s.toList n → checkCoerce .int (.str s) = .ok (.int n))
  -- a float: refused for NaN and infinities, otherwise truncated toward zero
  ∧ (∀ (f : Float) (w : Value), checkCoerce .int (.float f) = .ok w ↔
      (Float.isFinite' f = true ∧ ∃ q : Nat, w = .int (if (floatFrac f).1 then -(q : Int) else q) ∧
        q * (floatFrac f).2.2 ≤ (floatFrac f).2.1 ∧ (floatFrac f).2.1 < (q + 1) * (floatFrac f).2.2)))
  -- only a bool, a whole number, a float or text is ever converted (`int()` of a dict raises)
  ∧ (∀ (v w : Value), checkCoerce .int v = .ok w →
      (∃ b, v = .bool b) ∨ (∃ i, v = .int i) ∨ (∃ f, v = .float f) ∨ (∃ s, v = .str s))
  -- accepted text has at most 4,300 digits (CPython's limit)
  ∧ (∀ (s : String) (w : Value), checkCoerce .int (.str s) = .ok w → (s.toList.filter Char.isDigit).length ≤ 4300)

end HALean.Core

namespace HALean.Core
open HALean.Template

/--PRIMARY SPEC
The "make it a list" step turns `None` into the empty list, keeps a list as it is and wraps
anything else in a one-element list.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.ensure_list_keeps_data : Prop :=
  ensureList Value.none = Value.list []
  ∧ (∀ xs, ensureList (Value.list xs) = Value.list xs)
  ∧ (∀ v : Value, (match v with | .none | .list _ => False | _ => True) → ensureList v = Value.list [v])

end HALean.Core
