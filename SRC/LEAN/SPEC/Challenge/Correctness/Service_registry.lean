import Challenge.Definitions.HALeanSpec.SPECS_FOR_HUMANS.Correctness.ServiceRegistry

namespace HALeanProofs

/-- Service names are not case-sensitive: after registering a service (for example `Light.Turn_On`), the registry reports that it has the service under every spelling with the same lower-case form. -/
theorem has_after_register : HALeanSpec.has_after_register := sorry

/-- After a service is removed, the registry reports that it does not have it under any spelling, and (for a registry whose names are all lower case) calling it fails with "service not found", fires no event and logs nothing. -/
theorem service_removed : HALeanSpec.service_removed := sorry

/-- For a registry whose names are all lower case, calling a registered service is refused with a validation error, before any schema check, event or handler, when the caller asks for a response without waiting for the call to finish, when it asks for a response from a service that gives none, or when it does not ask for a response from a service that only works with one. -/
theorem service_return_response_rules : HALeanSpec.service_return_response_rules := sorry

end HALeanProofs
