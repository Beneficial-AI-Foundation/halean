# Correctness

HALean computes what Home Assistant computes.

## Proved here (PRIMARY specs)

### Run modes (`RunModes.lean`)

- `single_exclusive`: An automation in `single` mode starts a new run exactly when none of its runs is in progress.
- `restart_never_rejects`: An automation in `restart` mode never refuses a trigger.
- `queued_waits`: An automation in `queued` mode that has runs in progress, but not exactly `max` of them, puts a new trigger in the queue instead of running it at the same time.

### Conditions (`Conditions.lean`)

- `condition_and_exact`: An `and` condition (given the errors collected so far) is true exactly when no error was collected and none of its conditions is false or fails; it is false exactly when one of its conditions is false; it never comes out as "disabled". Disabled conditions inside it are skipped, as in Home Assistant.
- `condition_or_exact`: An `or` condition (given the errors collected so far) is true exactly when one of its conditions is true; it is false exactly when no error was collected and none of its conditions is true or fails; it never comes out as "disabled".
- `condition_not_is_negated_or`: A `not` condition gives exactly the opposite of an `or` of the same conditions (an error stays an error).
- `condition_edge_cases`: An empty `and` is true and an empty `or` is false. A disabled condition gives "no result" (Home Assistant's `None`), which `not` treats as false, so `not` of a disabled condition is true, while an `and` of only disabled conditions is true.
- `automation_conditions_exact`: An automation's conditions pass exactly when none of them is false and none of them fails with an error.
- `script_conditions_exact`: A script's list of conditions passes exactly when none of them is false or fails, and it comes out false exactly when some condition is false and all the conditions before it passed.

### Triggers (`Triggers.lean`)

- `state_match_from_to`: In a state trigger, `not_to` (or `not_from`) with a list of states matches exactly the states that `to` (or `from`) with the same list does not match, and a trigger with neither `from` nor `to` matches every state.

### Templates (`Templates.lean`)

- `templateCond_static`: A template condition whose text contains no template code (for example `value_template: "true"`) is decided by its text alone: it is true exactly when the text, ignoring upper/lower case, is "true".
- `render_static`: Rendering a template whose text contains no template code gives back that text unchanged, without evaluating anything.

### Helpers (`Helpers.lean`)

- `input_boolean_services`: For an on/off helper (`input_boolean`): toggling twice gives back the same helper, and toggling always changes its state; turning it on (or off) twice is the same as once, and afterwards its state is `on` (or `off`).
- `input_number_stays_in_range`: For a number helper (`input_number`): after a successful `set_value`, `increment` or `decrement`, the value is not below the minimum and not above the maximum, and the settings are unchanged. A `set_value` below the minimum or above the maximum is refused with an `Invalid` error. (A value that is not a number, NaN, is neither below nor above, as in Home Assistant.)
- `input_select_keeps_valid_option`: For a selection helper (`input_select`): after a successful `select_option`, `select_first`/`select_last` or `select_next`/`select_previous`, the current option is one of the options, which are unchanged. After a successful `set_options` with a non-empty list, the current option is one of the new options.
- `input_select_create_valid`: A selection helper created from settings with at least one option, and an initial option (if any) among them, starts with its current option among the options, whether or not a previous state is restored. Whenever the current option is among the options, the helper's state is that option, never `unknown`.
- `counter_stays_in_bounds`: For a counter helper whose minimum is not above its maximum: `increment`, `decrement` and `reset` leave the value within the bounds that are set. A successful `set_value` (whatever the bounds) stores exactly the requested value, which is within the bounds, and leaves the settings unchanged. (A new counter may start outside its bounds, as in Home Assistant.)
- `counter_clamp_le_max`: When a counter has a maximum, the value it computes for its next state is never above that maximum.
- `counter_min_le_clamp`: When a counter has a minimum that is not above its maximum (if it has one), the value it computes for its next state is never below that minimum.
- `timer_idle_after_cancel`: Cancelling or finishing a timer leaves it idle, with nothing scheduled, no remaining time and no end time, set back to its configured duration, and its callback is never due.

### Entity ids (`EntityIds.lean`)

- `validEntityId_iff`: An entity id (such as `light.kitchen`) is accepted exactly when it matches Home Assistant's pattern: a domain and an object id separated by a dot, each made of lower-case letters a-z, digits 0-9 and underscores, not starting or ending with an underscore, with no double underscore after the first character; one final line break is allowed, as in Python.
- `validDomain_iff`: A domain (such as `light`) is accepted exactly when it matches Home Assistant's pattern: lower-case letters a-z, digits 0-9 and underscores, not starting or ending with an underscore, with no double underscore after the first character; one final line break is allowed, as in Python.
- `splitEntityId_some`: Splitting an entity id gives the domain and the object id exactly when the id is the domain, a dot and the object id, the domain contains no dot, and neither part is empty.

### Text parsing (`TextParsing.lean`)

- `parseIntChars_iff`: Reading a whole number from plain (ASCII) text gives the same result as Python's `int()`: optional spaces, an optional + or - sign, digits possibly separated by single underscores, optional spaces; anything else is refused.
- `parseTimeSeconds_iff`: Reading a time of day such as `07:30` or `07:30:15` (plain ASCII text) gives the same result as Home Assistant's `parse_time`: the text is split at colons, the first two or three parts are read as whole numbers as Python does, hours must be 0-23 and minutes and seconds 0-59; the result is the number of seconds after midnight.
- `isTemplateString_iff`: A text is treated as a template exactly when Home Assistant would: it contains `{%`, `{{` or `{#`.
- `cvBooleanText_iff`: Reading yes/no from plain (ASCII) text gives the same result as Home Assistant: ignoring upper/lower case and surrounding spaces, `1`, `true`, `yes`, `on` and `enable` mean yes, `0`, `false`, `no`, `off` and `disable` mean no, and any other text is refused.
- `slugify_fixed_iff`: For a text the slug conversion can handle, the conversion leaves it unchanged exactly when it is empty or already a valid slug: lower-case letters a-z, digits and underscores, not starting or ending with an underscore and with no double underscore. This is what Home Assistant's `cv.slug` accepts.
- `slugifyChars_valid`: Every non-empty result of the slug conversion is a valid slug: lower-case letters a-z, digits and underscores, not starting or ending with an underscore and with no double underscore.

### State machine (`StateMachine.lean`)

- `set_same_only_reports`: Setting an entity to the state and attributes it already has (without forcing an update) changes nothing except its "last reported" time, and the only event fired is `state_reported`.
- `set_same_state_keeps_last_changed`: Setting an entity to the state it already has never moves its "last changed" time, whatever happens to its attributes.
- `set_frame`: Successfully setting the state of one entity stores that entity and leaves every other entity unchanged.
- `entity_ids_set_and_removed`: After successfully setting an entity, the known entity ids are the previous ones plus that id. After successfully removing an entity, they are the previous ones minus that id (in lower case).
- `domain_entity_ids_exact`: The list of entity ids of a domain contains exactly the stored entities of that domain, in the order they were added, each paired with its stored state.
- `remove_then_get_none`: After an entity (given in lower case) is successfully removed, looking it up finds nothing.
- `reserve_then_unavailable`: After an entity id (lower-case ASCII) is successfully reserved, it is reported as not available.

### Service registry (`ServiceRegistry.lean`)

- `has_after_register`: Service names are not case-sensitive: after registering a service (for example `Light.Turn_On`), the registry reports that it has the service under every spelling with the same lower-case form.
- `service_removed`: After a service is removed, the registry reports that it does not have it under any spelling, and (for a registry whose names are all lower case) calling it fails with "service not found", fires no event and logs nothing.
- `service_return_response_rules`: For a registry whose names are all lower case, calling a registered service is refused with a validation error, before any schema check, event or handler, when the caller asks for a response without waiting for the call to finish, when it asks for a response from a service that gives none, or when it does not ask for a response from a service that only works with one.
- `registry_names_lowercase`: Registering or removing a service keeps every domain and service name in the registry in lower case.

### Event bus (`EventBus.lean`)

- `once_at_most_once`: Starting from a new event bus, after any sequence of operations, every listener registered to run only once has received at most one event, even when it is removed during delivery, fires its own event type again, or listens to all events.
- `unsub_silent`: Starting from a new event bus, once a listener has been unsubscribed, it receives nothing more and stays out of the listener table, whatever operations follow.
- `gone_silent`: A listener that is not in the listener table, and whose number will never be handed out again, receives nothing more and stays out of the table, whatever operations follow.
- `unsub_gone`: Running the remove callback of a listener whose number was already handed out, which is stored at most once and only under its own event type, in a table without repeated event types, takes it out of the table for good.
- `reachable_wf`: Every event bus reached from a new one by any sequence of operations is well formed: listener numbers in the table were handed out already, no list holds a number twice, and every stored remove callback names a listener that sits only in the entry for its event type.
- `unsub_gone_wf`: On a well-formed event bus, successfully unsubscribing a stored handle takes its listener out of the table for good.
- `unsub_gone_reachable`: On any event bus reached from a new one, successfully unsubscribing a stored handle takes its listener out of the table for good, with no further conditions.
- `snapshot_match_all`: Delivering an event goes through the listeners of its type and then the listeners of all events, except for the event types Home Assistant excludes from "all events" (`homeassistant_close`, `state_reported`), which go only to the listeners of their type.

### Event delivery (`EventDelivery.lean`)

- `hass_quiet_while_dispatching`: While the event bus is delivering an event, nothing a listener or service handler does (firing events, writing or removing states, calling or registering services, starting tasks, resolving futures, at any nesting) delivers an event right away: it is queued, the delivery in progress continues, and no run-once listener is used up.
- `runListener_deliveries`: A listener run during a delivery (a plain callback or an `async def`) receives the event before the delivery goes on, and nothing else is delivered meanwhile, as long as the core does not reject the operation.
- `runJob_deliveries`: A listener job run during a delivery delivers the event only to itself (unless it is one of Home Assistant's own internal listeners, or a run-once listener that already ran), and uses up only its own run-once registration, as long as the core does not reject the operation.
- `dispatchLoop_deliveries`: A delivery hands the event to exactly the listeners that should get it (their filter passes, and a run-once listener has not run yet), once each, in the order of the listener list taken when the delivery started, as long as the core does not reject the operation.
- `fireInternal_first`: When no delivery is in progress, firing an event first delivers it, with its type, data and context, to every listener that should get it; everything those listeners cause comes after, as long as the core does not reject the operation.
- `set_delivers_first`: When no delivery is in progress, a successful state write first delivers its `state_changed` (or `state_reported`) event to every listener present that should get it, exactly once, before anything those listeners cause, as long as the core does not reject the operation.

### Scheduler (`Scheduler.lean`)

- `hass_keeps_ready_queue`: Nothing that runs without waiting (firing, delivering, listeners, scripts, service calls, starting or parking tasks, resolving futures) reorders the event loop's queue of ready work: it only adds to its end, and the main task's remaining work is untouched.
- `runHandle_fifo`: When the event loop runs the next piece of ready work, the work already waiting behind it stays in front of everything it adds, so work resumed earlier runs before work queued later.
- `resume_main_fifo`: When the main task resumes, the work already waiting in the event loop's queue stays in front of everything it adds.
- `blockTillDone_no_tasks`: When waiting for all work to finish (`async_block_till_done`) returns successfully, no task is left in Home Assistant's set of pending tasks.


## Not proved (open obligations)

- **Equivalence with Home Assistant.** Each translated function maps to its upstream Python function (`SRC/manifest.yaml`) and is **tested** against the real Home Assistant 2026.10.4 by differential tests, not proved equivalent, except the functions in Text parsing, Entity ids and Conditions above, which are proved to compute exactly what a written-out description of the upstream function computes.
- **Run modes over whole executions:** `queued` runs start in the order their triggers arrived; after a `restart` only the newest run is live; a run waiting on `parallel` branches continues only after all of them end; `continue_on_error` swallows only the errors Home Assistant does; a `for:` trigger fires at the first tick at least that long after its condition became true. Not proved yet (`PROPERTIES.md`).
- **Templates:** rendered results read back as the same value, and values HALean does not model lead to an error, never to a different result. Not proved yet.
- **Event bus and core:** draining the queue empties it within Home Assistant's limit; events fired during a delivery are delivered in the order they were fired; after `async_block_till_done` the ready queue is empty. Not proved yet.
- **Helpers connected to the engine** (for example "this input_boolean is never on while that timer is idle"): not stated yet; the helpers are not connected to the engine.
