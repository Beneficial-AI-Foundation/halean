# Spec dependencies

Generated from the elaborated proofs by `SRC/TOOLS/SpecGraph.lean` (`dependencies.json`) and
`SRC/TOOLS/spec_deps.py`. An edge A → B means the proof of A uses the proof of B. PRIMARY specs
are the ones no other spec's proof uses; SECONDARY specs are used by another spec's proof.

| Spec | Kind | Uses | Used by |
|---|---|---|---|
| `admit_bounded` | PRIMARY | - | - |
| `automation_conditions_exact` | PRIMARY | `condition_and_false_exact`, `condition_and_true_exact` | - |
| `blockTillDone_no_tasks` | PRIMARY | `hass_keeps_ready_queue` | - |
| `condition_and_false_exact` | SECONDARY | - | `automation_conditions_exact` |
| `condition_and_true_exact` | SECONDARY | - | `automation_conditions_exact` |
| `condition_edge_cases` | PRIMARY | - | - |
| `condition_not_is_negated_or` | PRIMARY | - | - |
| `condition_or_exact` | PRIMARY | - | - |
| `counter_clamp_le_max` | SECONDARY | - | `counter_stays_in_bounds` |
| `counter_min_le_clamp` | SECONDARY | - | `counter_stays_in_bounds` |
| `counter_stays_in_bounds` | PRIMARY | `counter_clamp_le_max`, `counter_min_le_clamp` | - |
| `cvBooleanText_iff` | PRIMARY | - | - |
| `dispatchLoop_deliveries` | SECONDARY | `runJob_deliveries` | `fireInternal_first` |
| `domain_entity_ids_exact` | PRIMARY | - | - |
| `engine_admission_keeps_inv` | SECONDARY | - | `engine_inv_step`, `engine_restart_keeps_inv` |
| `engine_handlers_keep_inv` | SECONDARY | - | `engine_inv_step`, `engine_restart_keeps_inv` |
| `engine_inv_step` | SECONDARY | `engine_admission_keeps_inv`, `engine_handlers_keep_inv`, `engine_restart_keeps_inv` | `engine_inv_steps`, `runs_bounded` |
| `engine_inv_steps` | SECONDARY | `engine_inv_step` | `runs_bounded` |
| `engine_restart_keeps_inv` | SECONDARY | `engine_admission_keeps_inv`, `engine_handlers_keep_inv` | `engine_inv_step` |
| `entity_ids_set_and_removed` | PRIMARY | - | - |
| `fireInternal_first` | SECONDARY | `dispatchLoop_deliveries` | `set_delivers_first` |
| `gone_silent` | SECONDARY | - | `unsub_silent` |
| `has_after_register` | PRIMARY | - | - |
| `hass_keeps_ready_queue` | SECONDARY | - | `blockTillDone_no_tasks`, `resume_main_fifo`, `runHandle_fifo` |
| `hass_quiet_while_dispatching` | SECONDARY | - | `runListener_deliveries` |
| `input_boolean_services` | PRIMARY | - | - |
| `input_number_stays_in_range` | PRIMARY | - | - |
| `input_select_create_valid` | PRIMARY | - | - |
| `input_select_keeps_valid_option` | PRIMARY | - | - |
| `isTemplateString_iff` | PRIMARY | - | - |
| `once_at_most_once` | PRIMARY | - | - |
| `parseIntChars_iff` | SECONDARY | - | `parseTimeSeconds_iff` |
| `parseTimeSeconds_iff` | PRIMARY | `parseIntChars_iff` | - |
| `queued_waits` | PRIMARY | - | - |
| `reachable_wf` | SECONDARY | - | `unsub_gone_reachable` |
| `registry_names_lowercase` | SECONDARY | - | `service_removed` |
| `remove_then_get_none` | PRIMARY | - | - |
| `render_static` | SECONDARY | - | `templateCond_static` |
| `reserve_then_unavailable` | PRIMARY | - | - |
| `restart_never_rejects` | PRIMARY | - | - |
| `resume_main_fifo` | PRIMARY | `hass_keeps_ready_queue` | - |
| `runHandle_fifo` | PRIMARY | `hass_keeps_ready_queue` | - |
| `runJob_deliveries` | SECONDARY | `runListener_deliveries` | `dispatchLoop_deliveries` |
| `runListener_deliveries` | SECONDARY | `hass_quiet_while_dispatching` | `runJob_deliveries` |
| `runs_bounded` | PRIMARY | `engine_inv_step`, `engine_inv_steps` | - |
| `schema_coerce_int_gives_int` | PRIMARY | - | - |
| `schema_ensure_list` | PRIMARY | - | - |
| `schema_in_not_in_exact` | PRIMARY | - | - |
| `schema_port_range` | PRIMARY | - | - |
| `schema_range_enforced` | PRIMARY | - | - |
| `script_conditions_exact` | PRIMARY | - | - |
| `service_removed` | PRIMARY | `registry_names_lowercase` | - |
| `service_return_response_rules` | PRIMARY | - | - |
| `set_delivers_first` | PRIMARY | `fireInternal_first` | - |
| `set_frame` | PRIMARY | - | - |
| `set_same_only_reports` | PRIMARY | - | - |
| `set_same_state_keeps_last_changed` | PRIMARY | - | - |
| `single_exclusive` | PRIMARY | - | - |
| `slugifyChars_valid` | SECONDARY | - | `slugify_fixed_iff` |
| `slugify_fixed_iff` | PRIMARY | `slugifyChars_valid` | - |
| `snapshot_match_all` | PRIMARY | - | - |
| `splitEntityId_some` | PRIMARY | - | - |
| `state_match_from_to` | PRIMARY | - | - |
| `templateCond_static` | PRIMARY | `render_static` | - |
| `timer_idle_after_cancel` | PRIMARY | - | - |
| `unsub_gone` | PRIMARY | - | - |
| `unsub_gone_reachable` | SECONDARY | `reachable_wf`, `unsub_gone_wf` | `unsub_silent` |
| `unsub_gone_wf` | SECONDARY | - | `unsub_gone_reachable` |
| `unsub_silent` | PRIMARY | `gone_silent`, `unsub_gone_reachable` | - |
| `validDomain_iff` | PRIMARY | - | - |
| `validEntityId_iff` | PRIMARY | - | - |
