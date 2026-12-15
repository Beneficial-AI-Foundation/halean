/-
  Text parsing (secondary specs: used by the proofs of other specs)

  Reading numbers, times, yes/no and slugs from text: each reader is proved equal to a hand-written
  Lean description of the Home Assistant or Python function. That the description matches the
  Python is checked by reading and tests, not proved.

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

namespace HALean.Template

/--SECONDARY SPEC
Reading a whole number from plain (ASCII) text follows a hand-written Lean description of the
grammar of Python's `int()`: optional spaces, an optional + or - sign, digits possibly separated by
single underscores, optional spaces; anything else is refused. That this description matches
Python is checked by reading and tests, not proved.
-/
def _root_.HALeanSpec.parseIntChars_iff : Prop :=
  ∀ (cs : List Char) (n : Int),
    parseIntChars cs = some n ↔ PyIntSpec cs n

end HALean.Template

namespace HALean.Automation
open HALean.Template

/--SECONDARY SPEC
Every non-empty result of the slug conversion is a valid slug: lower-case letters a-z, digits and
underscores, not starting or ending with an underscore and with no double underscore.
-/
def _root_.HALeanSpec.slugifyChars_valid : Prop :=
  ∀ (t : List Char) (hne : slugifyChars t ≠ []),
    ValidSlug (slugifyChars t)

end HALean.Automation

namespace HALean.Core

/--SECONDARY SPEC
An entity id (such as `light.kitchen`) passes HALean's `valid_entity_id` check exactly when it
matches Home Assistant's pattern with `\d` read as the ASCII digits: a domain and an object id
separated by a dot, each non-empty and made of lower-case letters a-z, digits 0-9 and underscores,
not starting or ending with an underscore, with no double underscore after the first character;
one final line break is allowed, as in Python. Python's `\d` also matches other Unicode digits (for
example `light.x٣`), which Home Assistant accepts and HALean refuses. The pattern is written out
in Lean (`EntityIdRe`); that it is Home Assistant's pattern is checked by reading and tests, not
proved.
-/
def _root_.HALeanSpec.validEntityId_iff : Prop :=
  ∀ (s : String),
    validEntityId s = true ↔ EntityIdRe s.toList
end HALean.Core

