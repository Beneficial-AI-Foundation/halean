/-
  Primary specs: Correctness / EntityIds.
  Statements only; the proofs are in `HALeanProofs` (theorem of the same name
  without `_spec`).
-/
import HALean.Core.State

namespace HALean.Core

/-- `(?!_)[\da-z_]+(?<!_)`, with `\d` read as ASCII digits. -/
def SlugRe (x : List Char) : Prop :=
  x ≠ [] ∧ (∀ c ∈ x, isSlugChar c) ∧ x.head? ≠ some '_' ∧ x.getLast? ≠ some '_'

/-- The lookahead `(?!.+__)` fails: one or more characters other than a
newline (`.`), then `__`. -/
def LaterDoubleUnderscore (cs : List Char) : Prop :=
  ∃ a b, cs = a ++ '_' :: '_' :: b ∧ a ≠ [] ∧ '\n' ∉ a

/-- `VALID_ENTITY_ID.match(entity_id) is not None`, with
`^(?!.+__)(?!_)[\da-z_]+(?<!_)\.(?!_)[\da-z_]+(?<!_)$`; Python's `$` also
matches before one final newline. -/
def EntityIdRe (cs : List Char) : Prop :=
  ¬ LaterDoubleUnderscore cs ∧
  ∃ d o, (cs = d ++ '.' :: o ∨ cs = d ++ '.' :: o ++ ['\n']) ∧ SlugRe d ∧ SlugRe o

/-- `VALID_DOMAIN.match(domain) is not None`, with
`^(?!.+__)(?!_)[\da-z_]+(?<!_)$`. -/
def DomainRe (cs : List Char) : Prop :=
  ¬ LaterDoubleUnderscore cs ∧ ∃ x, (cs = x ∨ cs = x ++ ['\n']) ∧ SlugRe x

/-- PRIMARY SPEC A piece of text is accepted as an entity id (such as light.kitchen) exactly when it has two parts joined by one dot, each part made only of lower-case letters a to z, digits 0 to 9 and underscores, neither part starting or ending with an underscore, and no double underscore anywhere after the first character; one newline at the very end is also tolerated. -/
def validEntityId_iff_spec : Prop :=
  ∀ (s : String),
    validEntityId s = true ↔ EntityIdRe s.toList

/-- PRIMARY SPEC A piece of text is accepted as a domain (such as light) exactly when it is made only of lower-case letters a to z, digits 0 to 9 and underscores, does not start or end with an underscore and has no double underscore after the first character; one newline at the very end is also tolerated. -/
def validDomain_iff_spec : Prop :=
  ∀ (s : String),
    validDomain s = true ↔ DomainRe s.toList

/-- PRIMARY SPEC Splitting an entity id at its first dot gives the pair (domain, name) exactly when the text is the domain, then a dot, then the name, where the domain contains no dot and neither part is empty. -/
def splitEntityId_some_spec : Prop :=
  ∀ (s d o : String),
    splitEntityId s = some (d, o) ↔
      s.toList = d.toList ++ '.' :: o.toList ∧ '.' ∉ d.toList ∧ d ≠ "" ∧ o ≠ ""

end HALean.Core
