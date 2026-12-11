/-
  Proofs of the specs about: Templates. Each one is the theorem that was proved before the
  specs existed (in the files next to this folder), typed by its spec.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.All

namespace HALeanProofs

theorem templateCond_static : HALeanSpec.templateCond_static := by
  delta HALeanSpec.templateCond_static; exact ⟨HALean.Automation.templateCond_static, HALean.Automation.templateCond_static_full⟩

theorem render_static : HALeanSpec.render_static := by
  delta HALeanSpec.render_static; exact HALean.Template.render_static

end HALeanProofs
