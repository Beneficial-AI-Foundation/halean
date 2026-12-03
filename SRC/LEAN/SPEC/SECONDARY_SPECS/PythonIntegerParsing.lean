/-
  Secondary spec: what Python's `int(text)` accepts. Its theorem is used by the
  proof of the primary time-of-day spec in
  `SPECS_FOR_HUMANS/Correctness/ReadingConfigValues.lean`. Not listed in `specs.csv`.
-/
import HALean.Template.PyInt

namespace HALean.Template

/-- Python's grammar for the digits of a base-10 integer:
`digit (["_"] digit)*`. -/
inductive DigitsUs : List Char → Prop
  | one {d} : d.isDigit → DigitsUs [d]
  | cons {d rest} : d.isDigit → DigitsUs rest → DigitsUs (d :: rest)
  | us {d rest} : d.isDigit → DigitsUs rest → DigitsUs (d :: '_' :: rest)

/-- `int(s) == n` for an ASCII string `s`: optional whitespace, an optional
sign, the digits, optional whitespace. -/
def PyIntSpec (cs : List Char) (n : Int) : Prop :=
  ∃ w1 sgn body w2, cs = w1 ++ sgn ++ body ++ w2 ∧
    (∀ c ∈ w1, pySpace c) ∧ (∀ c ∈ w2, pySpace c) ∧
    (sgn = [] ∨ sgn = ['+'] ∨ sgn = ['-']) ∧ DigitsUs body ∧
    n = (if sgn = ['-'] then -(digitValue body : Int) else digitValue body)

/-- Reading text as a whole number succeeds, giving the number n, exactly when the text is: optional blanks, an optional + or - sign, digits (single underscores allowed between digits), optional blanks, and n is the number those digits spell, negated for a minus sign. -/
def parseIntChars_iff_spec : Prop :=
  ∀ (cs : List Char) (n : Int),
    parseIntChars cs = some n ↔ PyIntSpec cs n


end HALean.Template
