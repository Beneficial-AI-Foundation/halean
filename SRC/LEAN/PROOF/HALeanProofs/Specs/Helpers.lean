/-
  Proofs of the specs about: Helpers. Each one is the theorem that was proved before the
  specs existed (in the files next to this folder), typed by its spec.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.All

namespace HALeanProofs

theorem input_boolean_services : HALeanSpec.input_boolean_services := by
  delta HALeanSpec.input_boolean_services; exact ⟨HALean.Helpers.InputBoolean.toggle_toggle, HALean.Helpers.InputBoolean.state_toggle, HALean.Helpers.InputBoolean.turnOn_idem, HALean.Helpers.InputBoolean.turnOff_idem, HALean.Helpers.InputBoolean.state_turnOn, HALean.Helpers.InputBoolean.state_turnOff⟩

theorem input_number_stays_in_range : HALeanSpec.input_number_stays_in_range := by
  delta HALeanSpec.input_number_stays_in_range; exact ⟨HALean.Helpers.InputNumber.setValue_bounded, HALean.Helpers.InputNumber.increment_bounded, HALean.Helpers.InputNumber.decrement_bounded, HALean.Helpers.InputNumber.setValue_error⟩

theorem input_select_keeps_valid_option : HALeanSpec.input_select_keeps_valid_option := by
  delta HALeanSpec.input_select_keeps_valid_option; exact ⟨HALean.Helpers.InputSelect.selectOption_valid, HALean.Helpers.InputSelect.selectIndex_valid, HALean.Helpers.InputSelect.offsetIndex_valid, HALean.Helpers.InputSelect.setOptions_valid⟩

theorem input_select_create_valid : HALeanSpec.input_select_create_valid := by
  delta HALeanSpec.input_select_create_valid; exact ⟨HALean.Helpers.InputSelect.create_valid, HALean.Helpers.InputSelect.state_of_valid⟩

theorem counter_stays_in_bounds : HALeanSpec.counter_stays_in_bounds := by
  delta HALeanSpec.counter_stays_in_bounds; exact ⟨HALean.Helpers.Counter.increment_inBounds, HALean.Helpers.Counter.decrement_inBounds, HALean.Helpers.Counter.reset_inBounds, HALean.Helpers.Counter.setValue_inBounds⟩

theorem counter_clamp_le_max : HALeanSpec.counter_clamp_le_max := by
  delta HALeanSpec.counter_clamp_le_max; exact HALean.Helpers.Counter.clamp_le_max

theorem counter_min_le_clamp : HALeanSpec.counter_min_le_clamp := by
  delta HALeanSpec.counter_min_le_clamp; exact HALean.Helpers.Counter.min_le_clamp

theorem timer_idle_after_cancel : HALeanSpec.timer_idle_after_cancel := by
  delta HALeanSpec.timer_idle_after_cancel; exact ⟨HALean.Helpers.Timer.toIdle_idle, HALean.Helpers.Timer.toIdle_not_due⟩

end HALeanProofs
