/-
  Proofs of the specs about: Helpers. Each one is the theorem that was proved before the
  specs existed (in the files next to this folder), typed by its spec.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.All

namespace HALeanProofs

theorem helpers_call_bridge : HALeanSpec.helpers_call_bridge :=
  HALean.Helpers.call_bridge

theorem selectTargets_all_in_domain : HALeanSpec.selectTargets_all_in_domain :=
  ⟨fun ids i h => HALean.Helpers.selectTargets_all_in_domain_aux ids i h, HALean.Helpers.call_all_bridge⟩

theorem helpers_call_stays_in_domain : HALeanSpec.helpers_call_stays_in_domain :=
  HALean.Helpers.call_stays_in_domain

theorem helper_service_effects : HALeanSpec.helper_service_effects := by
  delta HALeanSpec.helper_service_effects
  refine ⟨⟨HALean.Helpers.setValue_in_range, HALean.Helpers.selectOption_mem, HALean.Helpers.selectIndex_zero, HALean.Helpers.selectIndex_last, ?_, ?_, ?_, HALean.Helpers.Counter.setValue_off_step, fun e => ⟨rfl, rfl, by unfold HALean.Helpers.InputBoolean.toggle; split <;> rfl⟩, ?_⟩,
    helpers_call_bridge, HALean.Helpers.service_handlers_exec⟩
  · intro e h1 h2
    exact (by
      show HALean.Helpers.Counter.clamp e.cfg (e.value + e.cfg.step) = _
      exact HALean.Helpers.Counter.clamp_of _ _ h1 h2)
  · intro e h1 h2
    show HALean.Helpers.Counter.clamp e.cfg (e.value - e.cfg.step) = _
    exact HALean.Helpers.Counter.clamp_of _ _ h1 h2
  · intro e h1 h2
    show HALean.Helpers.Counter.clamp e.cfg e.cfg.initial = _
    exact HALean.Helpers.Counter.clamp_of _ _ h1 h2
  · intro cfg s hi hs
    simp [HALean.Helpers.InputSelect.Entity.create, hi, hs]

theorem input_boolean_services : HALeanSpec.input_boolean_services := by
  delta HALeanSpec.input_boolean_services; exact ⟨HALean.Helpers.InputBoolean.toggle_toggle, HALean.Helpers.InputBoolean.state_toggle, HALean.Helpers.InputBoolean.turnOn_idem, HALean.Helpers.InputBoolean.turnOff_idem, HALean.Helpers.InputBoolean.state_turnOn, HALean.Helpers.InputBoolean.state_turnOff, HALean.Helpers.InputBoolean.h_toggle, HALean.Helpers.InputBoolean.h_on, HALean.Helpers.InputBoolean.h_off, helpers_call_bridge⟩

theorem input_number_stays_in_range : HALeanSpec.input_number_stays_in_range := by
  delta HALeanSpec.input_number_stays_in_range; exact ⟨HALean.Helpers.InputNumber.setValue_bounded, HALean.Helpers.InputNumber.increment_bounded, HALean.Helpers.InputNumber.decrement_bounded, HALean.Helpers.InputNumber.setValue_error, HALean.Helpers.InputNumber.h_set, HALean.Helpers.InputNumber.h_inc, HALean.Helpers.InputNumber.h_dec, helpers_call_bridge⟩

theorem input_select_keeps_valid_option : HALeanSpec.input_select_keeps_valid_option := by
  delta HALeanSpec.input_select_keeps_valid_option; exact ⟨HALean.Helpers.InputSelect.selectOption_valid, HALean.Helpers.InputSelect.selectIndex_valid, HALean.Helpers.InputSelect.offsetIndex_valid, HALean.Helpers.InputSelect.setOptions_valid, HALean.Helpers.InputSelect.h_sel, HALean.Helpers.InputSelect.h_first, HALean.Helpers.InputSelect.h_last, HALean.Helpers.InputSelect.h_next, HALean.Helpers.InputSelect.h_prev, HALean.Helpers.InputSelect.h_opts, helpers_call_bridge⟩

theorem input_select_create_valid : HALeanSpec.input_select_create_valid := by
  delta HALeanSpec.input_select_create_valid; exact ⟨⟨⟨HALean.Helpers.InputSelect.create_valid, HALean.Helpers.InputSelect.state_of_valid⟩,
    HALean.Helpers.InputSelect.decode_initial⟩, HALean.Helpers.InputSelect.decode_accepts_iff⟩

theorem input_select_starts_at_initial : HALeanSpec.input_select_starts_at_initial := by
  delta HALeanSpec.input_select_starts_at_initial; exact HALean.Helpers.InputSelect.create_initial

theorem counter_stays_in_bounds : HALeanSpec.counter_stays_in_bounds := by
  delta HALeanSpec.counter_stays_in_bounds; exact ⟨HALean.Helpers.Counter.increment_inBounds, HALean.Helpers.Counter.decrement_inBounds, HALean.Helpers.Counter.reset_inBounds, HALean.Helpers.Counter.setValue_inBounds, fun e => ⟨HALean.Helpers.Counter.cfg_inc e, HALean.Helpers.Counter.cfg_dec e, HALean.Helpers.Counter.cfg_reset e⟩, HALean.Helpers.Counter.h_inc, HALean.Helpers.Counter.h_dec, HALean.Helpers.Counter.h_reset, HALean.Helpers.Counter.h_set, helpers_call_bridge⟩

theorem counter_clamp_le_max : HALeanSpec.counter_clamp_le_max := by
  delta HALeanSpec.counter_clamp_le_max; exact HALean.Helpers.Counter.clamp_le_max

theorem counter_min_le_clamp : HALeanSpec.counter_min_le_clamp := by
  delta HALeanSpec.counter_min_le_clamp; exact HALean.Helpers.Counter.min_le_clamp

theorem timer_idle_after_cancel : HALeanSpec.timer_idle_after_cancel := by
  delta HALeanSpec.timer_idle_after_cancel
  refine ⟨fun e => ⟨HALean.Helpers.Timer.atRest_toIdle e, rfl⟩, HALean.Helpers.Timer.toIdle_not_due, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, helpers_call_bridge⟩
  · intro e args now h
    obtain ⟨lt, hl⟩ := HALean.Helpers.Timer.cancel_exec e h
    show HALeanSpec.TimerAtRest (HALean.Helpers.Timer.cancel.exec e).1 ∧ (HALean.Helpers.Timer.cancel.exec e).1.cfg = e.cfg
    rw [hl]; exact ⟨HALean.Helpers.Timer.atRest_toIdle e, rfl⟩
  · intro e args now h
    obtain ⟨lt, hl⟩ := HALean.Helpers.Timer.finish_exec e now h
    show HALeanSpec.TimerAtRest ((HALean.Helpers.Timer.finish now).exec e).1 ∧ ((HALean.Helpers.Timer.finish now).exec e).1.cfg = e.cfg
    rw [hl]; exact ⟨HALean.Helpers.Timer.atRest_toIdle e, rfl⟩
  · intro e args now h
    exact ⟨HALean.Helpers.Timer.cancel_idle e h, HALean.Helpers.Timer.finish_idle e now h⟩
  · intro e now hi hd
    obtain ⟨lt, hl⟩ := HALean.Helpers.Timer.finished_exec e hi hd
    rw [hl]; exact ⟨HALean.Helpers.Timer.atRest_toIdle e, rfl⟩
  · intro e now h; exact HALean.Helpers.Timer.atRest_not_due e now h
  · intro cfg last e h; exact HALean.Helpers.Timer.create_inv cfg last e h
  · intro e s args now h; exact HALean.Helpers.Timer.handle_inv e s args now h
  · intro e h; exact HALean.Helpers.Timer.finished_inv e h

end HALeanProofs
