/-
  Primary specs: Correctness / Templates.
  Statements only; the proofs are in `HALeanProofs` (theorem of the same name
  without `_spec`).
-/
import HALean.Template.Syntax
import SECONDARY_SPECS.TemplateRendering
import HALean.Template.Render
import HALean.Automation.Engine

namespace HALean.Template

/-- `is_template_string(s)`: `"{" in s and ("{%" in s or "{{" in s or "{#" in s)`. -/
def TemplateStringSpec (cs : List Char) : Prop :=
  '{' ∈ cs ∧ ∃ a b c, cs = a ++ '{' :: c :: b ∧ (c = '%' ∨ c = '{' ∨ c = '#')


/-- PRIMARY SPEC A piece of configuration text is treated as a template exactly when it contains an opening brace { together with a brace-percent {%, double brace {{ or brace-hash {# marker. -/
def isTemplateString_iff_spec : Prop :=
  ∀ (s : String),
    isTemplateString s = true ↔ TemplateStringSpec s.toList

end HALean.Template

namespace HALean.Automation
open Lean

/-- PRIMARY SPEC An automation condition written as text without template markup is true exactly when that text, in lower case, is "true". -/
def templateCond_static_spec : Prop :=
  ∀ (env : CondEnv) (t : Template.Tmpl) (h : t.isStatic = true),
    templateCond env t = .ok (t.src.toLower == "true")

end HALean.Automation
