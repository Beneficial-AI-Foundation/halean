/-
  Service 4: the helper integrations (`input_boolean`, `input_number`,
  `input_select`, `input_text`, `counter`, `timer`), as pure state machines
  driven by their services. `HALean.Helpers.Component` joins them (setup,
  service calls, the timers' callbacks); proofs in `HALean.Helpers.Proofs`.
-/
import CODE.HALean.Helpers.Common
import CODE.HALean.Helpers.Pattern
import CODE.HALean.Helpers.InputBoolean
import CODE.HALean.Helpers.InputNumber
import CODE.HALean.Helpers.InputSelect
import CODE.HALean.Helpers.InputText
import CODE.HALean.Helpers.Counter
import CODE.HALean.Helpers.Timer
import CODE.HALean.Helpers.Component
