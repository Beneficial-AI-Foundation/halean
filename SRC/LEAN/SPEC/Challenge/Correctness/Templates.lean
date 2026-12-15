import Challenge.Definitions.HALeanSpec.SPECS_FOR_HUMANS.Correctness.Templates

namespace HALeanProofs

/-- A template condition whose text contains no template code (none of `{{`, `{%`, `{#`; for example `value_template: "true"`) is decided by its text alone, without evaluating anything: it is true exactly when the text, with leading and trailing white space removed and ignoring upper/lower case, is "true". White space here means the ASCII space, tab, carriage return and line feed (Home Assistant's `strip()` also removes other Unicode white space, such as the no-break space, which HALean does not). A condition loaded from such text (`value_template: "true"`) is compiled to that text with the surrounding white space removed, flagged as having no template code. (That the condition decoder compiles `value_template` this way is not proved: the decoder is a `partial` function, and so is the template name check it runs.) -/
theorem templateCond_static : HALeanSpec.templateCond_static := sorry

end HALeanProofs
