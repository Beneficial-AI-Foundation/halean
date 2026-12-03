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
A template condition whose text contains no template code (for example `value_template: "true"`)
is decided by its text alone: it is true exactly when the text, ignoring upper/lower case, is
"true".
-/
def _root_.HALeanSpec.templateCond_static : Prop :=
  ∀ (env : CondEnv) (t : Template.Tmpl) (h : t.isStatic = true),
    templateCond env t = .ok (t.src.toLower == "true")

end HALean.Automation

namespace HALean.Template
open Lean

/--PRIMARY SPEC
Rendering a template whose text contains no template code gives back that text unchanged, without
evaluating anything.
-/
def _root_.HALeanSpec.render_static : Prop :=
  ∀ (t : Tmpl) (ctx : Ctx) (h : t.isStatic = true),
    render t ctx false = .ok (.str t.src)

end HALean.Template
