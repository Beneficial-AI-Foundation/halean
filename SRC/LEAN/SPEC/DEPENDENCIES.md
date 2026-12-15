# Spec dependencies

Generated from the elaborated proofs by `SRC/TOOLS/SpecGraph.lean` (`dependencies.json`) and
`SRC/TOOLS/spec_deps.py`. An edge A → B means the proof of A uses the proof of B. PRIMARY specs
are the ones no other spec's proof uses; SECONDARY specs are used by another spec's proof.

| Spec | Kind | Uses | Used by |
|---|---|---|---|
| `admit_bounded` | PRIMARY | - | - |
| `admit_exact` | PRIMARY | - | - |
| `asyncCall_validates` | SECONDARY | - | `schema_coerce_int_gives_int`, `schema_in_not_in_exact`, `schema_port_range`, `schema_range_enforced` |
| `asyncSet_bridge` | SECONDARY | - | `domain_entity_ids_exact`, `entity_ids_set_and_removed`, `force_changes`, `set_fires_its_event`, `set_frame`, `set_same_only_reports`, `set_same_state_keeps_last_changed`, `set_then_get` |
| `automation_conditions_exact` | PRIMARY | `condition_and_true_exact` | - |
| `blockTillDone_no_tasks` | PRIMARY | `hass_keeps_ready_queue` | - |
| `blockTillDone_returns_idle` | PRIMARY | - | - |
| `call_valid_reaches_handler` | PRIMARY | - | - |
| `coerce_int_value` | PRIMARY | `parseIntChars_iff` | - |
| `condition_and_false_exact` | PRIMARY | - | - |
| `condition_and_true_exact` | SECONDARY | - | `automation_conditions_exact` |
| `condition_dispatch` | SECONDARY | - | `condition_not_is_negated_or`, `condition_or_exact` |
| `condition_edge_cases` | PRIMARY | - | - |
| `condition_not_is_negated_or` | PRIMARY | `condition_dispatch` | - |
| `condition_or_exact` | PRIMARY | `condition_dispatch` | - |
| `continue_on_error_cv_boolean` | PRIMARY | - | - |
| `counter_clamp_le_max` | SECONDARY | - | `counter_stays_in_bounds` |
| `counter_min_le_clamp` | SECONDARY | - | `counter_stays_in_bounds` |
| `counter_stays_in_bounds` | PRIMARY | `counter_clamp_le_max`, `counter_min_le_clamp`, `helpers_call_bridge` | - |
| `cvBooleanText_iff` | PRIMARY | - | - |
| `cvEntityIdStr_iff` | PRIMARY | `validEntityId_iff` | - |
| `dispatchLoop_deliveries` | SECONDARY | `runJob_deliveries` | `fireInternal_first`, `set_delivers_first` |
| `domain_entity_ids_exact` | PRIMARY | `asyncSet_bridge` | - |
| `engine_admission_keeps_inv` | SECONDARY | - | `engine_inv_step`, `engine_restart_keeps_inv` |
| `engine_handlers_keep_inv` | SECONDARY | - | `engine_inv_step`, `engine_restart_keeps_inv` |
| `engine_inv_step` | SECONDARY | `engine_admission_keeps_inv`, `engine_handlers_keep_inv`, `engine_restart_keeps_inv` | `engine_inv_steps`, `runs_bounded` |
| `engine_inv_steps` | SECONDARY | `engine_inv_step` | `runs_bounded` |
| `engine_restart_keeps_inv` | SECONDARY | `engine_admission_keeps_inv`, `engine_handlers_keep_inv` | `engine_inv_step` |
| `ensure_list_keeps_data` | PRIMARY | - | - |
| `entity_bounds_checked` | PRIMARY | - | - |
| `entity_ids_set_and_removed` | PRIMARY | `asyncSet_bridge` | - |
| `finished_run_removed` | PRIMARY | - | - |
| `fireInternal_first` | SECONDARY | `dispatchLoop_deliveries` | `snapshot_match_all` |
| `force_changes` | PRIMARY | `asyncSet_bridge` | - |
| `gone_silent` | SECONDARY | - | `unsub_gone`, `unsub_silent` |
| `has_after_register` | PRIMARY | - | - |
| `hass_call_refused` | PRIMARY | - | - |
| `hass_keeps_ready_queue` | SECONDARY | - | `blockTillDone_no_tasks`, `resume_main_fifo`, `runHandle_fifo` |
| `hass_quiet_while_dispatching` | SECONDARY | - | `runListener_deliveries` |
| `helper_service_effects` | PRIMARY | `helpers_call_bridge` | - |
| `helpers_call_bridge` | SECONDARY | - | `counter_stays_in_bounds`, `helper_service_effects`, `input_boolean_services`, `input_number_stays_in_range`, `input_select_keeps_valid_option`, `timer_idle_after_cancel` |
| `helpers_call_stays_in_domain` | PRIMARY | - | - |
| `input_boolean_services` | PRIMARY | `helpers_call_bridge` | - |
| `input_number_stays_in_range` | PRIMARY | `helpers_call_bridge` | - |
| `input_select_create_valid` | PRIMARY | - | - |
| `input_select_keeps_valid_option` | PRIMARY | `helpers_call_bridge` | - |
| `input_select_starts_at_initial` | PRIMARY | - | - |
| `isTemplateString_iff` | PRIMARY | - | - |
| `once_at_most_once` | PRIMARY | `reachable_wf` | - |
| `once_leaves_table` | PRIMARY | - | - |
| `parseIntChars_iff` | SECONDARY | - | `coerce_int_value`, `parseTimeSeconds_iff`, `schema_port_range`, `timeBound_refuses_nonstring` |
| `parseTimeSeconds_iff` | PRIMARY | `parseIntChars_iff` | - |
| `queued_waits` | PRIMARY | - | - |
| `reachable_wf` | SECONDARY | - | `once_at_most_once`, `unsub_gone_reachable` |
| `registry_frame` | PRIMARY | - | - |
| `registry_names_lowercase` | PRIMARY | - | - |
| `remove_succeeds` | PRIMARY | - | - |
| `remove_then_get_none` | PRIMARY | - | - |
| `render_static` | SECONDARY | - | `templateCond_static` |
| `reserve_available_exact` | PRIMARY | - | - |
| `reserve_then_unavailable` | PRIMARY | - | - |
| `restart_never_rejects` | PRIMARY | - | - |
| `resume_main_fifo` | PRIMARY | `hass_keeps_ready_queue` | - |
| `runHandle_fifo` | PRIMARY | `hass_keeps_ready_queue` | - |
| `runJob_deliveries` | SECONDARY | `runListener_deliveries` | `dispatchLoop_deliveries` |
| `runListener_deliveries` | SECONDARY | `hass_quiet_while_dispatching` | `runJob_deliveries` |
| `runs_bounded` | PRIMARY | `engine_inv_step`, `engine_inv_steps` | - |
| `schema_coerce_int_gives_int` | PRIMARY | `asyncCall_validates` | - |
| `schema_ensure_list` | PRIMARY | - | - |
| `schema_in_not_in_exact` | PRIMARY | `asyncCall_validates` | - |
| `schema_port_range` | PRIMARY | `asyncCall_validates`, `parseIntChars_iff` | - |
| `schema_range_enforced` | PRIMARY | `asyncCall_validates` | - |
| `script_conditions_exact` | PRIMARY | - | - |
| `selectTargets_all_in_domain` | PRIMARY | - | - |
| `service_removed` | PRIMARY | - | - |
| `service_return_response_rules` | PRIMARY | - | - |
| `set_delivers_first` | PRIMARY | `dispatchLoop_deliveries` | - |
| `set_fires_its_event` | PRIMARY | `asyncSet_bridge` | - |
| `set_frame` | PRIMARY | `asyncSet_bridge` | - |
| `set_same_only_reports` | PRIMARY | `asyncSet_bridge` | - |
| `set_same_state_keeps_last_changed` | PRIMARY | `asyncSet_bridge` | - |
| `set_then_get` | PRIMARY | `asyncSet_bridge` | - |
| `single_exclusive` | PRIMARY | - | - |
| `slugifyChars_valid` | SECONDARY | - | `slugify_fixed_iff` |
| `slugify_fixed_iff` | PRIMARY | `slugifyChars_valid` | - |
| `snapshot_match_all` | PRIMARY | `fireInternal_first` | - |
| `splitEntityId_some` | PRIMARY | - | - |
| `state_match_from_to` | PRIMARY | - | - |
| `templateCond_static` | PRIMARY | `render_static` | - |
| `timeBound_refuses_nonstring` | PRIMARY | `parseIntChars_iff` | - |
| `timer_idle_after_cancel` | PRIMARY | `helpers_call_bridge` | - |
| `unsub_gone` | PRIMARY | `gone_silent` | - |
| `unsub_gone_reachable` | SECONDARY | `reachable_wf`, `unsub_gone_wf` | `unsub_silent` |
| `unsub_gone_wf` | SECONDARY | - | `unsub_gone_reachable` |
| `unsub_keeps_others` | PRIMARY | - | - |
| `unsub_silent` | PRIMARY | `gone_silent`, `unsub_gone_reachable` | - |
| `validDomain_iff` | PRIMARY | - | - |
| `validEntityId_iff` | SECONDARY | - | `cvEntityIdStr_iff` |
