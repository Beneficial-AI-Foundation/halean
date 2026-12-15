/-
  Templates

  Templates without template code.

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

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
A template condition whose text contains no template code (none of `{{`, `{%`, `{#`; for example
`value_template: "true"`) is decided by its text alone, without evaluating anything: it is true
exactly when the text, with leading and trailing white space removed and ignoring upper/lower case,
is "true". White space here means the ASCII space, tab, carriage return and line feed (Home
Assistant's `strip()` also removes other Unicode white space, such as the no-break space, which
HALean does not). A condition loaded from such text (`value_template: "true"`) is compiled to that
text with the surrounding white space removed, flagged as having no template code. (That the
condition decoder compiles `value_template` this way is not proved: the decoder is a `partial`
function, and so is the template name check it runs.)
-/
def _root_.HALeanSpec.templateCond_static : Prop :=
  (∀ (env : CondEnv) (t : Template.Tmpl) (h : t.isStatic = true),
    templateCond env t = .ok (t.src.toLower == "true"))
  ∧ (∀ (raw : String), Template.isTemplateString raw = false →
    Template.compile raw = .ok { src := raw.trim, isStatic := true, nodes := [.text raw.trim] } ∧
    ∀ (nm : List String) (t : Template.Tmpl), compileTemplate raw nm = .ok t →
      ∀ (env : CondEnv), evalCond env (.template t) = .ok (some (raw.trim.toLower == "true")))

end HALean.Automation
