/-
  Text parsing: Python's `int()`, `parse_time`, `is_template_string`, `cv.boolean` and `cv.slug`, written as predicates.

  Definitions used only to state specs (moved here from the proof files, with
  their names and namespaces unchanged, so the proofs and the specs share them).
-/
import CODE.HALean.Template.PyInt
import CODE.HALean.Template.ParseTime
import CODE.HALean.Template.Syntax
import CODE.HALean.Template.CvBoolean
import CODE.HALean.Automation.Slugify

namespace HALean.Template

/-- Python's grammar for the digits of a base-10 integer:
`digit (["_"] digit)*`. -/
inductive DigitsUs : List Char → Prop
  | one {d} : d.isDigit → DigitsUs [d]
  | cons {d rest} : d.isDigit → DigitsUs rest → DigitsUs (d :: rest)
  | us {d rest} : d.isDigit → DigitsUs rest → DigitsUs (d :: '_' :: rest)

end HALean.Template

namespace HALean.Template

/-- `int(s) == n` for an ASCII string `s`: optional whitespace, an optional
sign, the digits, optional whitespace. -/
def PyIntSpec (cs : List Char) (n : Int) : Prop :=
  ∃ w1 sgn body w2, cs = w1 ++ sgn ++ body ++ w2 ∧
    (∀ c ∈ w1, pySpace c) ∧ (∀ c ∈ w2, pySpace c) ∧
    (sgn = [] ∨ sgn = ['+'] ∨ sgn = ['-']) ∧ DigitsUs body ∧
    n = (if sgn = ['-'] then -(digitValue body : Int) else digitValue body)

end HALean.Template

namespace HALean.Template

/-- `int(cs) == n` as `parse_time` needs it: `PyIntSpec`, for a text of at most 4,300 digits
(CPython's `int()` raises `ValueError` on more; underscores, the sign and white space are not
counted). -/
def PyIntLimitedSpec (cs : List Char) (n : Int) : Prop :=
  PyIntSpec cs n ∧ (cs.filter Char.isDigit).length ≤ 4300

/-- `parse_time(s)` is the time `t` seconds after midnight. -/
def ParseTimeSpec (s : String) (t : Nat) : Prop :=
  ∃ p0 p1 rest h m sec, s.toList.splitOn ':' = p0 :: p1 :: rest ∧
    PyIntLimitedSpec p0 h ∧ PyIntLimitedSpec p1 m ∧
    ((rest = [] ∧ sec = 0) ∨ ∃ p2 r, rest = p2 :: r ∧ PyIntLimitedSpec p2 sec) ∧
    0 ≤ h ∧ h < 24 ∧ 0 ≤ m ∧ m < 60 ∧ 0 ≤ sec ∧ sec < 60 ∧
    (t : Int) = h * 3600 + m * 60 + sec

end HALean.Template

namespace HALean.Template

/-- `is_template_string(s)`: `"{" in s and ("{%" in s or "{{" in s or "{#" in s)`. -/
def TemplateStringSpec (cs : List Char) : Prop :=
  '{' ∈ cs ∧ ∃ a b c, cs = a ++ '{' :: c :: b ∧ (c = '%' ∨ c = '{' ∨ c = '#')

end HALean.Template

namespace HALean.Template

/-- Upstream on an ASCII string `s`: `s.lower()` is a word of `b`'s list with
whitespace around it (so `.strip()` gives the word). -/
def CvBooleanSpec (s : String) (b : Bool) : Prop :=
  ∃ w w1 w2, (b = true ∧ w ∈ CV_TRUE_WORDS ∨ b = false ∧ w ∈ CV_FALSE_WORDS) ∧
    s.toList.map Char.toLower = w1 ++ w.toList ++ w2 ∧
    (∀ c ∈ w1, pyIsSpace c) ∧ (∀ c ∈ w2, pyIsSpace c)

end HALean.Template

namespace HALean.Automation
open HALean.Template

/-- A valid slug: non-empty, `[0-9a-z_]`, no leading or trailing `_`, no `__`. -/
def ValidSlug (cs : List Char) : Prop :=
  cs ≠ [] ∧ (∀ c ∈ cs, c.isDigit ∨ ('a' ≤ c ∧ c ≤ 'z') ∨ c = '_') ∧
  cs.head? ≠ some '_' ∧ cs.getLast? ≠ some '_' ∧ ¬ ∃ a b, cs = a ++ '_' :: '_' :: b

end HALean.Automation
