/-
  Templates (secondary specs: used by the proofs of other specs)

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

namespace HALean.Template
open Lean

/--SECONDARY SPEC
Rendering a template whose text contains no template code gives back that text unchanged, without
evaluating anything.
-/
def _root_.HALeanSpec.render_static : Prop :=
  ∀ (t : Tmpl) (ctx : Ctx) (h : t.isStatic = true),
    render t ctx false = .ok (.str t.src)

end HALean.Template
