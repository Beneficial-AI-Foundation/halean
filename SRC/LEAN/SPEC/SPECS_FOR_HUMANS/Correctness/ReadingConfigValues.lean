/-
  Primary specs: Correctness / ReadingConfigValues.
  Statements only; the proofs are in `HALeanProofs` (theorem of the same name
  without `_spec`).
-/
import SECONDARY_SPECS.PythonIntegerParsing
import HALean.Template.ParseTime
import HALean.Template.CvBoolean
import HALean.Automation.Slugify

namespace HALean.Template

/-- `parse_time(s)` is the time `t` seconds after midnight. -/
def ParseTimeSpec (s : String) (t : Nat) : Prop :=
  ∃ p0 p1 rest h m sec, s.toList.splitOn ':' = p0 :: p1 :: rest ∧
    PyIntSpec p0 h ∧ PyIntSpec p1 m ∧
    ((rest = [] ∧ sec = 0) ∨ ∃ p2 r, rest = p2 :: r ∧ PyIntSpec p2 sec) ∧
    0 ≤ h ∧ h < 24 ∧ 0 ≤ m ∧ m < 60 ∧ 0 ≤ sec ∧ sec < 60 ∧
    (t : Int) = h * 3600 + m * 60 + sec

/-- PRIMARY SPEC Reading a time of day such as 07:30 or 07:30:15 succeeds, giving t seconds after midnight, exactly when the text splits at colons into hours (0 to 23), minutes (0 to 59) and optionally seconds (0 to 59), each read as a whole number as above, t is hours times 3600 plus minutes times 60 plus seconds, and anything after the third part is ignored. -/
def parseTimeSeconds_iff_spec : Prop :=
  ∀ (s : String) (t : Nat),
    parseTimeSeconds s = some t ↔ ParseTimeSpec s t

/-- Upstream on an ASCII string `s`: `s.lower()` is a word of `b`'s list with
whitespace around it (so `.strip()` gives the word). -/
def CvBooleanSpec (s : String) (b : Bool) : Prop :=
  ∃ w w1 w2, (b = true ∧ w ∈ CV_TRUE_WORDS ∨ b = false ∧ w ∈ CV_FALSE_WORDS) ∧
    s.toList.map Char.toLower = w1 ++ w.toList ++ w2 ∧
    (∀ c ∈ w1, pyIsSpace c) ∧ (∀ c ∈ w2, pyIsSpace c)

/-- PRIMARY SPEC Reading text as a yes/no answer succeeds with "yes" exactly when, ignoring capital letters and surrounding blanks, the text is 1, true, yes, on or enable, and succeeds with "no" exactly when it is 0, false, no, off or disable. -/
def cvBooleanText_iff_spec : Prop :=
  ∀ (s : String) (b : Bool),
    cvBooleanText s = some b ↔ CvBooleanSpec s b

end HALean.Template

namespace HALean.Automation
open HALean.Template

/-- A valid slug: non-empty, `[0-9a-z_]`, no leading or trailing `_`, no `__`. -/
def ValidSlug (cs : List Char) : Prop :=
  cs ≠ [] ∧ (∀ c ∈ cs, c.isDigit ∨ ('a' ≤ c ∧ c ≤ 'z') ∨ c = '_') ∧
  cs.head? ≠ some '_' ∧ cs.getLast? ≠ some '_' ∧ ¬ ∃ a b, cs = a ++ '_' :: '_' :: b

/-- PRIMARY SPEC For any text that the app can turn into a slug (an identifier of lower-case letters, digits and underscores), turning it into a slug leaves it unchanged exactly when it is empty or is already a valid slug: only lower-case letters a to z, digits 0 to 9 and underscores, not starting or ending with an underscore, and with no double underscore. -/
def slugify_fixed_iff_spec : Prop :=
  ∀ (s : String) (hs : slugify? s ≠ none),
    slugify? s = some s ↔ s = "" ∨ ValidSlug s.toList

end HALean.Automation
