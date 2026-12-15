/-
  Text parsing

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

/--PRIMARY SPEC
Reading a time of day such as `07:30` or `07:30:15` (plain ASCII text) with HALean's
`parseTimeSeconds` gives exactly what a hand-written Lean model of Home Assistant's `parse_time`
says, with the one exception that numbers of any length are read: the text is split at colons, the
first two or three parts are read as whole numbers with Python's `int()` grammar (surrounding
whitespace, an optional sign, digits with single underscores between them; unlike CPython, HALean
does not refuse a part with more than 4,300 digits), later parts are ignored, hours must be 0-23
and minutes and seconds 0-59; the result is the number of seconds after midnight. That this model
matches Home Assistant's Python is checked by reading and tests, not proved.
-/
def _root_.HALeanSpec.parseTimeSeconds_iff : Prop :=
  ∀ (s : String) (t : Nat),
    parseTimeSeconds s = some t ↔ ParseTimeSpec s t

end HALean.Template

namespace HALean.Template

/--PRIMARY SPEC
HALean's `isTemplateString` is true of a text exactly when the text contains `{%`, `{{` or `{#`.
That this is the test Home Assistant makes is checked by reading and tests, not proved.
-/
def _root_.HALeanSpec.isTemplateString_iff : Prop :=
  ∀ (s : String),
    isTemplateString s = true ↔ TemplateStringSpec s.toList

end HALean.Template

namespace HALean.Template

/--PRIMARY SPEC
HALean's `cvBooleanText` reads yes/no from plain (ASCII) text exactly as a hand-written Lean model
of Home Assistant's `cv.boolean` says: ignoring upper/lower case and surrounding spaces, `1`,
`true`, `yes`, `on` and `enable` mean yes, `0`, `false`, `no`, `off` and `disable` mean no, and any
other text is refused. That this model matches Home Assistant's Python is checked by reading and
tests, not proved.
-/
def _root_.HALeanSpec.cvBooleanText_iff : Prop :=
  ∀ (s : String) (b : Bool),
    cvBooleanText s = some b ↔ CvBooleanSpec s b

end HALean.Template

namespace HALean.Automation
open HALean.Template

/--PRIMARY SPEC
HALean's slug conversion leaves a text unchanged exactly when it is empty or already a valid slug:
lower-case letters a-z, digits and underscores, not starting or ending with an underscore and with
no double underscore. This holds for every text (a text the conversion does not model, such as
non-ASCII text, is neither empty nor a valid slug). That these are the texts Home Assistant's
`cv.slug` accepts is checked by reading and tests, not proved.
-/
def _root_.HALeanSpec.slugify_fixed_iff : Prop :=
  ∀ (s : String),
    slugify? s = some s ↔ s = "" ∨ ValidSlug s.toList

end HALean.Automation
