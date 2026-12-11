# Response to spec review 2 (commit 0909913, 48 specs)

Branch `review2-spec-fixes`. `lake build SPEC PROOF halean-automation halean-script halean-helpers`
is green, no `sorry`, only propext / Classical.choice / Quot.sound. Statements were never weakened;
a replacement whose proof is open was left out and marked `-- Review 2: skipped, <reason>` above the
spec in Lean. `specs.csv` and `SPEC/DEPENDENCIES.md` were regenerated.

## Applied
- **Run modes and limits:** `runs_bounded` (no "whatever happens"; limits stated; conjunct over
  `processLine` of `halean-automation`), `admit_bounded` (redundant hypothesis dropped),
  `single_exclusive`, `queued_waits`, `restart_never_rejects` (provable conjuncts), new `admit_exact`.
- **Conditions, triggers, templates:** `condition_or_exact`, `condition_not_is_negated_or`,
  `condition_edge_cases`, `automation_conditions_exact`, `script_conditions_exact`,
  `state_match_from_to`, `templateCond_static`, new `condition_dispatch`.
- **Code fixes with new specs:** `timeBound_refuses_nonstring` (a non-text `before`/`after` is refused),
  `continue_on_error_cv_boolean` (read like `cv.boolean`), `helpers_call_stays_in_domain`
  (`entity_id: all` no longer crosses domains).
- **Helpers:** `input_boolean_services`, `input_number_stays_in_range`, `input_select_keeps_valid_option`,
  `counter_stays_in_bounds`, `timer_idle_after_cancel`, new `helper_service_effects`.
- **Core model:** `set_same_only_reports`, `set_same_state_keeps_last_changed`, `set_frame`,
  `entity_ids_set_and_removed`, `domain_entity_ids_exact`, `once_at_most_once`, `unsub_gone`,
  `snapshot_match_all`, `set_delivers_first` (A, B), `runHandle_fifo`, `resume_main_fifo`, the four
  `schema_*` specs (proved conjuncts only); new `set_then_get`, `force_changes`, `remove_succeeds`,
  `reserve_available_exact`, `call_valid_reaches_handler`, `registry_frame`, `unsub_keeps_others`,
  `blockTillDone_returns_idle`, `coerce_int_value`, `ensure_list_keeps_data`, `cvEntityIdStr_iff`.
- **English only:** `parseTimeSeconds_iff` (4,300-digit limit), `validEntityId_iff` / `validDomain_iff`
  (`\d` is ASCII), `slugify_fixed_iff` (hypothesis dropped), `has_after_register`, `service_removed`
  (ASCII), `unsub_silent`, `schema_ensure_list`, `blockTillDone_no_tasks`; "same result as Home
  Assistant" now says the match with Home Assistant is tested, not proved.

## Skipped (not redone, with the reason)
- `runs_bounded` for `halean-script` (script entities): proof open.
- `restartRun_starts` (so `restart_never_rejects` is partial): needs an induction over the handlers.
- `set_delivers_first` conjunct (C), exactly-once: needs a new induction over the dispatch loop.
- `set_same_only_reports` conjunct (b), `pyEq` conjunct of `schema_in_not_in_exact`, the one-field
  schema bridges, `input_select_create_valid` setup clause: depend on the partial `pyEq`,
  `Validator.run`, `runMapping`, decoders.
- `finished_run_removed`, `once_leaves_table`, `blockTillDone_all_done`, `slugify_runs`: proofs open.
- "Tested against HA 2026.10.4" stays a test, not a proof (see README).

## Reclassified
By the AGENTS.md rule (PRIMARY = used by no other spec's proof), these headline specs are now used by
stronger ones and moved to SECONDARY_SPECS, so they no longer have their own `specs.csv` row:
`automation_conditions_exact`, `condition_or_exact`, `input_boolean_services`,
`set_same_state_keeps_last_changed`, `snapshot_match_all`, `unsub_gone`, `validEntityId_iff`,
`call_valid_reaches_handler`, `force_changes`, `reserve_available_exact`.

# Response to the reverse-Lamport review (claims, commit 0909913)

- **Already fixed by the review-2 changes (merged):** S06 `runs_bounded` (script case stated as not covered),
  S17, S19, S22, S23 (wording), S32, S42, S48 (model scope).
- **Fixed here, README:** the demo isolation claim (unpack in an empty directory; the archive overwrites
  `halean-demo/ha/configuration.yaml`); the differential claim now names its one exception
  (`strptime('2026年', '%Y年')`); `continue_on_error` "always stop the run" now names the template and
  entity-format errors raised inside a called service; the `runs_bounded` sentence says every later `init`
  needs `max ≥ 1`.
- **Fixed here, code:** an automation with `max_exceeded` other than `warning` is now reported as
  `unsupported` instead of silently accepted (`checkMaxExceeded`). Checked on the built `halean-automation`, and pinned by a regression
  scenario (`unsupported.yaml`: `silent` refused, engine-only because real HA accepts it; `config_invalid.yaml`: `warning`
  accepted, differential against HA). Run against Docker HA 2026.10.4: live e2e 3/3, differential suite 761 passed, 0 failed.
- **Fixed here, spec English:** S16 `state_match_from_to` (a trigger with only `not_to` is not "no `to`/`from`"),
  S28 `input_select_create_valid` (`unknown` only when an option is named `unknown`), S30
  `timer_idle_after_cancel` (running or paused timers), S45 `set_delivers_first` (a listener's logged
  error comes before the next delivery), S48 `blockTillDone_no_tasks` (model scope).
- **Not changed:** S06 for `halean-script` (proof open, stated as not covered).
