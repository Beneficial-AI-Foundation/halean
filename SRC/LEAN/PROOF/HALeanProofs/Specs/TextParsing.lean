/-
  Proofs of the specs about: Text parsing. Each one is the theorem that was proved before the
  specs existed (in the files next to this folder), typed by its spec.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.All

namespace HALeanProofs

theorem parseIntChars_iff : HALeanSpec.parseIntChars_iff := by
  delta HALeanSpec.parseIntChars_iff; exact HALean.Template.parseIntChars_iff

theorem parseTimeSeconds_iff : HALeanSpec.parseTimeSeconds_iff := by
  delta HALeanSpec.parseTimeSeconds_iff; exact HALean.Template.parseTimeSeconds_iff

theorem isTemplateString_iff : HALeanSpec.isTemplateString_iff := by
  delta HALeanSpec.isTemplateString_iff; exact HALean.Template.isTemplateString_iff

theorem cvBooleanText_iff : HALeanSpec.cvBooleanText_iff := by
  delta HALeanSpec.cvBooleanText_iff; exact HALean.Template.cvBooleanText_iff

theorem slugify_fixed_iff : HALeanSpec.slugify_fixed_iff := by
  delta HALeanSpec.slugify_fixed_iff; exact HALean.Automation.slugify_fixed_iff_total

theorem slugifyChars_valid : HALeanSpec.slugifyChars_valid := by
  delta HALeanSpec.slugifyChars_valid; exact HALean.Automation.slugifyChars_valid

end HALeanProofs
