/-
  Secondary spec: a template without markup is never evaluated. Its theorem is
  used by the proof of the primary template-condition spec in
  `SPECS_FOR_HUMANS/Correctness/Templates.lean`. Not listed in `specs.csv`.
-/
import HALean.Template.Render

namespace HALean.Template

/-- A template that contains no template markup is never evaluated: rendering it, without converting the result to a number or other type, returns its own text unchanged. -/
def render_static_spec : Prop :=
  ∀ (t : Tmpl) (ctx : Ctx) (h : t.isStatic = true),
    render t ctx false = .ok (.str t.src)

end HALean.Template
