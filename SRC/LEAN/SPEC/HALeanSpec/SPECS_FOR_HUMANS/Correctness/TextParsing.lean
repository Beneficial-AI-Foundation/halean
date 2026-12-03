/-
  Text parsing

  Reading numbers, times, yes/no and slugs from text, exactly as Home Assistant and Python do.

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

/--PRIMARY SPEC
Reading a whole number from plain (ASCII) text gives the same result as Python's `int()`: optional
spaces, an optional + or - sign, digits possibly separated by single underscores, optional spaces;
anything else is refused.
-/
def _root_.HALeanSpec.parseIntChars_iff : Prop :=
  ∀ (cs : List Char) (n : Int),
    parseIntChars cs = some n ↔ PyIntSpec cs n

end HALean.Template

namespace HALean.Template

/--PRIMARY SPEC
Reading a time of day such as `07:30` or `07:30:15` (plain ASCII text) gives the same result as
Home Assistant's `parse_time`: the text is split at colons, the first two or three parts are read
as whole numbers as Python does, hours must be 0-23 and minutes and seconds 0-59; the result is
the number of seconds after midnight.
-/
def _root_.HALeanSpec.parseTimeSeconds_iff : Prop :=
  ∀ (s : String) (t : Nat),
    parseTimeSeconds s = some t ↔ ParseTimeSpec s t

end HALean.Template

namespace HALean.Template

/--PRIMARY SPEC
A text is treated as a template exactly when Home Assistant would: it contains `{%`, `{{` or `{#`.
-/
def _root_.HALeanSpec.isTemplateString_iff : Prop :=
  ∀ (s : String),
    isTemplateString s = true ↔ TemplateStringSpec s.toList

end HALean.Template

namespace HALean.Template

/--PRIMARY SPEC
Reading yes/no from plain (ASCII) text gives the same result as Home Assistant: ignoring
upper/lower case and surrounding spaces, `1`, `true`, `yes`, `on` and `enable` mean yes, `0`,
`false`, `no`, `off` and `disable` mean no, and any other text is refused.
-/
def _root_.HALeanSpec.cvBooleanText_iff : Prop :=
  ∀ (s : String) (b : Bool),
    cvBooleanText s = some b ↔ CvBooleanSpec s b

end HALean.Template

namespace HALean.Automation
open HALean.Template

/--PRIMARY SPEC
For a text the slug conversion can handle, the conversion leaves it unchanged exactly when it is
empty or already a valid slug: lower-case letters a-z, digits and underscores, not starting or
ending with an underscore and with no double underscore. This is what Home Assistant's `cv.slug`
accepts.
-/
def _root_.HALeanSpec.slugify_fixed_iff : Prop :=
  ∀ (s : String) (hs : slugify? s ≠ none),
    slugify? s = some s ↔ s = "" ∨ ValidSlug s.toList

end HALean.Automation

namespace HALean.Automation
open HALean.Template

/--PRIMARY SPEC
Every non-empty result of the slug conversion is a valid slug: lower-case letters a-z, digits and
underscores, not starting or ending with an underscore and with no double underscore.
-/
def _root_.HALeanSpec.slugifyChars_valid : Prop :=
  ∀ (t : List Char) (hne : slugifyChars t ≠ []),
    ValidSlug (slugifyChars t)

end HALean.Automation
