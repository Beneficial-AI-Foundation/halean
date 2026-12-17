import Challenge.Definitions.HALeanSpec.SPECS_FOR_HUMANS.Correctness.ServiceRegistry

namespace HALeanProofs

/-- Service names are not case-sensitive for ASCII letters: after registering a service (for example `Light.Turn_On`), the registry reports that it has the service under every spelling with the same ASCII lower-case form. (Non-ASCII names are outside the model; the drivers refuse them.) The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem has_after_register : HALeanSpec.has_after_register := sorry

/-- After a service is removed, the registry reports that it does not have it under any spelling that differs only in ASCII letter case, and (for a registry whose names are all lower case) calling it fails with "service not found", fires no event and logs nothing. (Non-ASCII names are outside the model; the drivers refuse them.) The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem service_removed : HALeanSpec.service_removed := sorry

/-- For a registry whose names are all lower case, calling a registered service is refused with a validation error, before any schema check, event or handler, when the caller asks for a response without waiting for the call to finish, when it asks for a response from a service that gives none, or when it does not ask for a response from a service that only works with one. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem service_return_response_rules : HALeanSpec.service_return_response_rules := sorry

/-- Registering a service stores it under its ASCII lower-case names, and registering or removing one service leaves the entry of every service whose ASCII lower-case names differ unchanged. (Non-ASCII names are outside the model; the drivers refuse them.) The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem registry_frame : HALeanSpec.registry_frame := sorry

/-- Registering or removing a service keeps every domain and service name in the registry in ASCII lower case (no letter A-Z). (Non-ASCII names are outside the model; the drivers refuse them.) The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem registry_names_lowercase : HALeanSpec.registry_names_lowercase := sorry

/-- For a registry whose names are all lower case, a call to a registered service without a schema that breaks none of the `return_response` rules (it does not ask for a response without waiting, or from a service that gives none, and does ask for one from a service that only works with one) fires exactly one `call_service` event and returns what the handler's outcome gives: `None` for a call that does not wait, the handler's error for one that waits, `None` for one that waits without asking for a response, and the handler's dict for one that waits and asks for one. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem call_valid_reaches_handler : HALeanSpec.call_valid_reaches_handler := sorry

/-- In the joined core (state machine, event bus and service registry run together), awaiting a service call that the registry refuses (unknown service, a `return_response` rule, or the schema) raises exactly that error, writes no output, fires no `call_service` event and leaves the whole core unchanged. This is stated for a call that carries its context and that the model supports. This holds for a call awaited anywhere in the core (by the driver, a script or a service handler), below the call-depth limit. The shipped programs `halean-automation` and `halean-script` do not contain or run this code. -/
theorem hass_call_refused : HALeanSpec.hass_call_refused := sorry

end HALeanProofs
