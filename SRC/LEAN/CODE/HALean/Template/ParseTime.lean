/-
  `dt_util.parse_time`, shared by templates and automation configs
  (`cv.time`). Proved in `HALean/Template/ParseTimeSpec.lean`.
-/
import CODE.HALean.Template.PyInt

namespace HALean.Template

/-- CPython's limit on the digits of a decimal text `int()` converts
(`sys.int_info.default_max_str_digits`): a text with more digits raises `ValueError`. -/
def MAX_STR_DIGITS : Nat := 4300

/-- `int(part)` of `parse_time`: `parseIntChars`, and CPython's refusal (`ValueError`) of a
text with more than `MAX_STR_DIGITS` digits (underscores, the sign and white space are not
counted). -/
def parseTimePart (cs : List Char) : Option Int :=
  if (cs.filter Char.isDigit).length ≤ MAX_STR_DIGITS then parseIntChars cs else none

/-- `int(parts[2]) if len(parts) > 2 else 0` of `parse_time`, given the parts
after the minutes. -/
def parseTimeSecond : List (List Char) → Option Int
  | [] => some 0
  | p2 :: _ => parseTimePart p2

/-- `dt_util.parse_time` (what `cv.time` does with a string), as seconds
since midnight: `str.split(":")`, at least two parts, `int()` of the first
two and of the third if there is one (later parts are ignored), then
`datetime.time(hour, minute, second)`; `None` on a `ValueError`, which includes a part with more
than 4,300 digits. Proved: `HALean.Template.parseTimeSeconds_iff`. Non-ASCII text (where
Python's `int()` also takes other digits) gives `none`. -/
def parseTimeSeconds (s : String) : Option Nat :=
  match s.toList.splitOn ':' with
  | p0 :: p1 :: rest => do
    let h ← parseTimePart p0
    let m ← parseTimePart p1
    let sec ← parseTimeSecond rest
    if 0 ≤ h ∧ h < 24 ∧ 0 ≤ m ∧ m < 60 ∧ 0 ≤ sec ∧ sec < 60 then
      some (h * 3600 + m * 60 + sec).toNat
    else none
  | _ => none

end HALean.Template
