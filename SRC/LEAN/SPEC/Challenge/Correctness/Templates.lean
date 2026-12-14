import Challenge.Definitions.HALeanSpec.SPECS_FOR_HUMANS.Correctness.Templates

namespace HALeanProofs

/-- A template condition whose text contains no template code (for example `value_template: "true"`) is decided by its text alone: it is true exactly when the text, ignoring upper/lower case, is "true". -/
theorem templateCond_static : HALeanSpec.templateCond_static := sorry

end HALeanProofs
