import Challenge.Definitions.HALeanSpec.SPECS_FOR_HUMANS.Correctness.TextParsing

namespace HALeanProofs

/-- Reading a time of day such as `07:30` or `07:30:15` (plain ASCII text) gives the same result as Home Assistant's `parse_time`: the text is split at colons, the first two or three parts are read as whole numbers as Python does, hours must be 0-23 and minutes and seconds 0-59; the result is the number of seconds after midnight. -/
theorem parseTimeSeconds_iff : HALeanSpec.parseTimeSeconds_iff := sorry

/-- A text is treated as a template exactly when Home Assistant would: it contains `{%`, `{{` or `{#`. -/
theorem isTemplateString_iff : HALeanSpec.isTemplateString_iff := sorry

/-- Reading yes/no from plain (ASCII) text gives the same result as Home Assistant: ignoring upper/lower case and surrounding spaces, `1`, `true`, `yes`, `on` and `enable` mean yes, `0`, `false`, `no`, `off` and `disable` mean no, and any other text is refused. -/
theorem cvBooleanText_iff : HALeanSpec.cvBooleanText_iff := sorry

/-- For a text the slug conversion can handle, the conversion leaves it unchanged exactly when it is empty or already a valid slug: lower-case letters a-z, digits and underscores, not starting or ending with an underscore and with no double underscore. This is what Home Assistant's `cv.slug` accepts. -/
theorem slugify_fixed_iff : HALeanSpec.slugify_fixed_iff := sorry

end HALeanProofs
