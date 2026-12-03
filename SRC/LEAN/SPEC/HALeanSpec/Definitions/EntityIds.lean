/-
  Entity ids and domains: the regexes of `valid_entity_id` and `valid_domain`, as predicates.

  Definitions used only to state specs (moved here from the proof files, with
  their names and namespaces unchanged, so the proofs and the specs share them).
-/
import CODE.HALean.Core.State

namespace HALean.Core

/-- `(?!_)[\da-z_]+(?<!_)`, with `\d` read as ASCII digits. -/
def SlugRe (x : List Char) : Prop :=
  x ≠ [] ∧ (∀ c ∈ x, isSlugChar c) ∧ x.head? ≠ some '_' ∧ x.getLast? ≠ some '_'

end HALean.Core

namespace HALean.Core

/-- The lookahead `(?!.+__)` fails: one or more characters other than a
newline (`.`), then `__`. -/
def LaterDoubleUnderscore (cs : List Char) : Prop :=
  ∃ a b, cs = a ++ '_' :: '_' :: b ∧ a ≠ [] ∧ '\n' ∉ a

end HALean.Core

namespace HALean.Core

/-- `VALID_ENTITY_ID.match(entity_id) is not None`, with
`^(?!.+__)(?!_)[\da-z_]+(?<!_)\.(?!_)[\da-z_]+(?<!_)$`; Python's `$` also
matches before one final newline. -/
def EntityIdRe (cs : List Char) : Prop :=
  ¬ LaterDoubleUnderscore cs ∧
  ∃ d o, (cs = d ++ '.' :: o ∨ cs = d ++ '.' :: o ++ ['\n']) ∧ SlugRe d ∧ SlugRe o

end HALean.Core

namespace HALean.Core

/-- `VALID_DOMAIN.match(domain) is not None`, with
`^(?!.+__)(?!_)[\da-z_]+(?<!_)$`. -/
def DomainRe (cs : List Char) : Prop :=
  ¬ LaterDoubleUnderscore cs ∧ ∃ x, (cs = x ∨ cs = x ++ ['\n']) ∧ SlugRe x

end HALean.Core
