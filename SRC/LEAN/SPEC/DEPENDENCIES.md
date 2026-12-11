# Spec dependencies

Generated from the elaborated proofs by `SRC/TOOLS/SpecGraph.lean` (`dependencies.json`) and
`SRC/TOOLS/spec_deps.py`. An edge A → B means the proof of A uses the proof of B. PRIMARY specs
are the ones no other spec's proof uses; SECONDARY specs are used by another spec's proof.

| Spec | Kind | Uses | Used by |
|---|---|---|---|
| `TriggerAdmission` | SECONDARY | - | `admit_exact`, `automation_conditions_exact`, `queued_waits`, `restart_never_rejects`, `single_exclusive` |
| `admit_bounded` | PRIMARY | - | - |
| `admit_exact` | PRIMARY | `TriggerAdmission` | - |
| `asyncCall_validates` | SECONDARY | - | `schema_coerce_int_gives_int`, `schema_in_not_in_exact`, `schema_port_range`, `schema_range_enforced` |
| `asyncSet_bridge` | PRIMARY | `set_same_state_keeps_last_changed` | - |
| `automation_conditions_exact` | SECONDARY | `TriggerAdmission`, `condition_and_false_exact`, `condition_and_true_exact` | `single_exclusive` |
| `blockTillDone_no_tasks` | PRIMARY | `hass_keeps_ready_queue` | - |
| `blockTillDone_returns_idle` | PRIMARY | - | - |
| `call_valid_reaches_handler` | SECONDARY | - | `service_return_response_rules` |
| `coerce_int_value` | PRIMARY | - | - |
| `condition_and_false_exact` | SECONDARY | - | `automation_conditions_exact` |
| `condition_and_true_exact` | SECONDARY | - | `automation_conditions_exact` |
| `condition_dispatch` | PRIMARY | `condition_or_exact` | - |
| `condition_edge_cases` | PRIMARY | - | - |
| `condition_not_is_negated_or` | PRIMARY | `condition_or_exact` | - |
| `condition_or_exact` | SECONDARY | - | `condition_dispatch`, `condition_not_is_negated_or` |
| `continue_on_error_cv_boolean` | PRIMARY | - | - |
| `counter_clamp_le_max` | SECONDARY | - | `counter_stays_in_bounds` |
| `counter_min_le_clamp` | SECONDARY | - | `counter_stays_in_bounds` |
| `counter_stays_in_bounds` | PRIMARY | `counter_clamp_le_max`, `counter_min_le_clamp`, `input_boolean_services` | - |
| `cvBooleanText_iff` | PRIMARY | - | - |
| `cvEntityIdStr_iff` | PRIMARY | `validEntityId_iff` | - |
| `dispatchLoop_deliveries` | SECONDARY | `runJob_deliveries` | `set_delivers_first`, `snapshot_match_all` |
| `domain_entity_ids_exact` | PRIMARY | `reserve_available_exact`, `set_same_state_keeps_last_changed` | - |
| `engine_admission_keeps_inv` | SECONDARY | - | `engine_inv_step`, `engine_restart_keeps_inv` |
| `engine_handlers_keep_inv` | SECONDARY | - | `engine_inv_step`, `engine_restart_keeps_inv` |
| `engine_inv_step` | SECONDARY | `engine_admission_keeps_inv`, `engine_handlers_keep_inv`, `engine_restart_keeps_inv` | `engine_inv_steps`, `runs_bounded` |
| `engine_inv_steps` | SECONDARY | `engine_inv_step` | `runs_bounded` |
| `engine_restart_keeps_inv` | SECONDARY | `engine_admission_keeps_inv`, `engine_handlers_keep_inv` | `engine_inv_step` |
| `ensure_list_keeps_data` | PRIMARY | - | - |
| `entity_ids_set_and_removed` | PRIMARY | `set_same_state_keeps_last_changed` | - |
| `fireInternal_first` | PRIMARY | `snapshot_match_all` | - |
| `force_changes` | SECONDARY | `set_same_state_keeps_last_changed` | `set_frame`, `set_same_state_keeps_last_changed`, `set_then_get` |
| `gone_silent` | SECONDARY | `unsub_gone` | `unsub_gone`, `unsub_silent` |
| `has_after_register` | PRIMARY | - | - |
| `hass_keeps_ready_queue` | SECONDARY | - | `blockTillDone_no_tasks`, `resume_main_fifo`, `runHandle_fifo` |
| `hass_quiet_while_dispatching` | SECONDARY | - | `runListener_deliveries` |
| `helper_service_effects` | PRIMARY | - | - |
| `helpers_call_bridge` | SECONDARY | - | `input_boolean_services` |
| `helpers_call_stays_in_domain` | PRIMARY | - | - |
| `input_boolean_services` | SECONDARY | `helpers_call_bridge` | `counter_stays_in_bounds`, `input_number_stays_in_range`, `input_select_keeps_valid_option`, `timer_idle_after_cancel` |
| `input_number_stays_in_range` | PRIMARY | `input_boolean_services` | - |
| `input_select_create_valid` | PRIMARY | - | - |
| `input_select_keeps_valid_option` | PRIMARY | `input_boolean_services` | - |
| `isTemplateString_iff` | PRIMARY | - | - |
| `once_at_most_once` | PRIMARY | `reachable_wf`, `unsub_gone` | - |
| `parseIntChars_iff` | SECONDARY | - | `parseTimeSeconds_iff` |
| `parseTimeSeconds_iff` | PRIMARY | `parseIntChars_iff` | - |
| `queued_waits` | PRIMARY | `TriggerAdmission` | - |
| `reachable_wf` | SECONDARY | - | `once_at_most_once`, `unsub_gone_reachable` |
| `registry_frame` | PRIMARY | - | - |
| `registry_names_lowercase` | SECONDARY | - | `service_removed` |
| `remove_succeeds` | PRIMARY | `reserve_available_exact` | - |
| `remove_then_get_none` | PRIMARY | - | - |
| `render_static` | SECONDARY | - | `templateCond_static` |
| `reserve_available_exact` | SECONDARY | - | `domain_entity_ids_exact`, `remove_succeeds`, `set_same_state_keeps_last_changed` |
| `reserve_then_unavailable` | PRIMARY | - | - |
| `restart_never_rejects` | PRIMARY | `TriggerAdmission` | - |
| `resume_main_fifo` | PRIMARY | `hass_keeps_ready_queue` | - |
| `runHandle_fifo` | PRIMARY | `hass_keeps_ready_queue` | - |
| `runJob_deliveries` | SECONDARY | `runListener_deliveries` | `dispatchLoop_deliveries` |
| `runListener_deliveries` | SECONDARY | `hass_quiet_while_dispatching` | `runJob_deliveries` |
| `runs_bounded` | PRIMARY | `engine_inv_step`, `engine_inv_steps` | - |
| `schema_coerce_int_gives_int` | PRIMARY | `asyncCall_validates` | - |
| `schema_ensure_list` | PRIMARY | - | - |
| `schema_in_not_in_exact` | PRIMARY | `asyncCall_validates` | - |
| `schema_port_range` | PRIMARY | `asyncCall_validates` | - |
| `schema_range_enforced` | PRIMARY | `asyncCall_validates` | - |
| `script_conditions_exact` | PRIMARY | - | - |
| `selectTargets_all_in_domain` | PRIMARY | - | - |
| `service_removed` | PRIMARY | `registry_names_lowercase` | - |
| `service_return_response_rules` | PRIMARY | `call_valid_reaches_handler` | - |
| `set_delivers_first` | PRIMARY | `dispatchLoop_deliveries` | - |
| `set_frame` | PRIMARY | `force_changes`, `set_same_state_keeps_last_changed` | - |
| `set_same_only_reports` | PRIMARY | `set_same_state_keeps_last_changed` | - |
| `set_same_state_keeps_last_changed` | SECONDARY | `force_changes`, `reserve_available_exact` | `asyncSet_bridge`, `domain_entity_ids_exact`, `entity_ids_set_and_removed`, `force_changes`, `set_frame`, `set_same_only_reports`, `set_then_get` |
| `set_then_get` | PRIMARY | `force_changes`, `set_same_state_keeps_last_changed` | - |
| `single_exclusive` | PRIMARY | `TriggerAdmission`, `automation_conditions_exact` | - |
| `slugifyChars_valid` | SECONDARY | - | `slugify_fixed_iff` |
| `slugify_fixed_iff` | PRIMARY | `slugifyChars_valid` | - |
| `snapshot_match_all` | SECONDARY | `dispatchLoop_deliveries` | `fireInternal_first` |
| `splitEntityId_some` | PRIMARY | - | - |
| `state_match_from_to` | PRIMARY | - | - |
| `templateCond_static` | PRIMARY | `render_static` | - |
| `timeBound_refuses_nonstring` | PRIMARY | - | - |
| `timer_idle_after_cancel` | PRIMARY | `input_boolean_services` | - |
| `unsub_gone` | SECONDARY | `gone_silent` | `gone_silent`, `once_at_most_once` |
| `unsub_gone_reachable` | SECONDARY | `reachable_wf`, `unsub_gone_wf` | `unsub_silent` |
| `unsub_gone_wf` | SECONDARY | - | `unsub_gone_reachable` |
| `unsub_keeps_others` | PRIMARY | - | - |
| `unsub_silent` | PRIMARY | `gone_silent`, `unsub_gone_reachable` | - |
| `validDomain_iff` | PRIMARY | - | - |
| `validEntityId_iff` | SECONDARY | - | `cvEntityIdStr_iff` |
