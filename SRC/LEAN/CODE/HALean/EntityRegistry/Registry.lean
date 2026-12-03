/-
  `helpers/entity_registry.py::EntityRegistry`: entity id generation and
  availability, validation, `async_get_or_create`, `async_remove`, the update
  path and the `async_clear_*` / `async_entries_for_*` helpers, over the
  entity map and indexes of `Items.lean`.

  Not translated (each is named in `manifest.yaml`):
  * storage: `_async_load`, `_data_to_save`, `async_schedule_save`, the
    migrations (`EntityRegistryStore`), `as_storage_fragment`, the JSON
    representations (`display_json_repr`, `partial_json_repr`, ...);
  * the events (`EVENT_ENTITY_REGISTRY_UPDATED`) and logging, issues and
    `verify_event_loop_thread`; the cleanup listeners (`_async_setup_*`);
  * the device-registry coupling (`async_device_modified`, which re-derives
    entities from device changes) and `async_migrate_entries`; reads of the
    device, area, floor and config-entry registries go through `Env`;
  * timestamps (`created_at`, `modified_at`) and `compat_aliases`;
  * `get_initial_options`: a new entry starts with empty options unless it is
    restored from a deleted entry;
  * the `isinstance`/`Hashable` checks of `_validate_item`, which the types of
    the model make unfailable;
  * `time.time()`: `orphaned_timestamp` takes a caller-supplied `now`
    (whole seconds).

  Upstream mutates the registry before several of its `raise`s (for example
  `async_get_or_create` pops the deleted entry before it generates an entity
  id). A `raise` is `Except.error` here and the half-done change is not
  returned.
-/
import CODE.HALean.EntityRegistry.Names
import CODE.HALean.EntityRegistry.Items

open Lean HALean.Core

namespace HALean.EntityRegistry

/-- `ORPHANED_ENTITY_KEEP_SECONDS` -/
def ORPHANED_ENTITY_KEEP_SECONDS : Nat := 3600 * 24 * 30

/-- `DeletedRegistryEntry` -/
structure Deleted where
  entityId : String
  uniqueId : String
  platform : String
  aliases : List Alias := []
  areaId : Option String := none
  categories : List (String × String) := []
  configEntryId : Option String := none
  configSubentryId : Option String := none
  deviceClass : Option String := none
  disabledBy : Upd (Option Disabler) := .val none
  hiddenBy : Upd (Option Hider) := .val none
  icon : Option String := none
  id : String
  labels : List String := []
  name : Option String := none
  options : Upd (List (String × Json)) := .val []
  orphanedTimestamp : Option Nat := none

/-- `DeletedRegistryEntry.domain` -/
def Deleted.domain (d : Deleted) : String := ((splitEntityId d.entityId).map (·.1)).getD ""

/-- `EntityRegistry`: `entities` and `deleted_entities` (keyed by `(domain,
platform, unique_id)`), and the one setting. -/
structure Registry where
  entities : Items := {}
  deleted : List ((String × String × String) × Deleted) := []
  /-- `settings.entity_id_parts` -/
  entityIdParts : Option (List EntityNamePart) := none
  deriving Inhabited

namespace Registry

/-- `async_is_registered` -/
def isRegistered (r : Registry) (entityId : String) : Bool := r.entities.contains entityId

/-- `async_get`: `_entities_data.get(x) or entities.get_entry(x)` -/
def get? (r : Registry) (entityIdOrUuid : String) : Option Entry :=
  match r.entities.get? entityIdOrUuid with
  | some e => some e
  | none => r.entities.getEntry entityIdOrUuid

/-- `async_get_entity_id` -/
def getEntityId (r : Registry) (domain platform uniqueId : String) : Option String :=
  r.entities.getEntityId (domain, platform, uniqueId)

/-- `async_device_ids` -/
def deviceIds (r : Registry) : List String := r.entities.getDeviceIds

/-- `_entity_id_available`: not registered, and `hass.states.async_available`
(not in the state machine, not reserved; it lower-cases its argument, which is
only modelled for ASCII, like `StateMachine.asyncAvailable`). -/
def entityIdAvailable (env : Env) (r : Registry) (entityId : String) : M Bool :=
  if r.entities.contains entityId then pure false
  else if !isAsciiStr entityId then throw (.unsupported "entity id is not ASCII")
  else pure !(env.statesTaken.contains (lowerAscii entityId))

/-- The `while` of `async_get_available_entity_id`. `fuel` only makes Lean
accept the loop; it is chosen (in `getAvailableEntityId`) larger than the number
of ids that can be taken, so it never runs out. -/
def availLoop (env : Env) (r : Registry) (preferred : String) (current : Option String)
    (reserved : Option (List String)) : Nat → Nat → String → M String
  | 0, _, _ => throw (.unsupported "entity id search did not end")
  | fuel + 1, tries, test => do
    let bad ← do
      let av ← entityIdAvailable env r test
      pure ((!av && some test != current) || (reserved.any (·.contains test)))
    if bad then
      let tries := tries + 1
      let lenSuffix := (toString tries).length + 1
      availLoop env r preferred current reserved fuel tries
        (String.ofList (preferred.toList.take (MAX_LENGTH_STATE_ENTITY_ID - lenSuffix)) ++ s!"_{tries}")
    else pure test

/-- `async_get_available_entity_id`. `slugify(suggested_object_id)` cannot
raise, so the domain length check (which comes after it upstream) is done
first: the two orders agree except where `slugify?` does not model the text,
and there upstream's `MaxLengthExceeded` is the right answer. -/
def getAvailableEntityId (env : Env) (r : Registry) (domain suggestedObjectId : String)
    (currentEntityId : Option String := none) (reservedEntityIds : Option (List String) := none) :
    M String := do
  if domain.length > MAX_LENGTH_STATE_DOMAIN then
    throw (.maxLengthExceeded domain "domain" MAX_LENGTH_STATE_DOMAIN)
  let some slug := HALean.Automation.slugify? suggestedObjectId
    | throw (.unsupported "slugify of this text is not modelled")
  let preferred := s!"{domain}.{slug}"
  let testString := String.ofList (preferred.toList.take MAX_LENGTH_STATE_ENTITY_ID)
  let fuel := r.entities.data.length + env.statesTaken.length +
    (reservedEntityIds.getD []).length + 2
  availLoop env r preferred currentEntityId reservedEntityIds fuel 1 testString

/-- `async_generate_entity_id`: deprecated, logs the deprecation and calls
`async_get_available_entity_id`. -/
def generateEntityId (env : Env) (r : Registry) (domain suggestedObjectId : String)
    (currentEntityId : Option String := none) (reservedEntityIds : Option (List String) := none) :
    M String :=
  getAvailableEntityId env r domain suggestedObjectId currentEntityId reservedEntityIds

/-- The default of `settings.entity_id_parts` -/
def defaultParts : List EntityNamePart := [.area, .parentDevice, .device, .entity]

/-- `_async_generate_entity_id` -/
def generateEntityIdFor (env : Env) (r : Registry) (areaId : Option String)
    (currentEntityId : Option String) (deviceId : Option String) (domain : String)
    (hasEntityName : Bool) (name : Option String) (objectIdBase : Option String)
    (platform : String) (reservedEntityIds : Option (List String))
    (suggestedObjectId : Option String) (uniqueId : String) : M String := do
  let parts := r.entityIdParts.getD defaultParts
  let objectId ← getFullEntityName env
    { areaId, deviceId, fallback := s!"{platform}_{uniqueId}", hasEntityName, name
      nextNamePart := entityNextNamePart areaId deviceId, originalName := objectIdBase
      overriddenName := suggestedObjectId, parts, unprefixName := true }
  getAvailableEntityId env r domain objectId currentEntityId reservedEntityIds

/-- `async_regenerate_entity_id` -/
def regenerateEntityId (env : Env) (r : Registry) (e : Entry)
    (reservedEntityIds : Option (List String) := none) : M String :=
  generateEntityIdFor env r e.areaId (some e.entityId) e.deviceId e.domain e.hasEntityName e.name
    e.objectIdBase e.platform reservedEntityIds e.suggestedObjectId e.uniqueId

/-! ## validation -/

/-- `_validate_item`, the checks that can fail on the model's types, in
upstream's order. -/
def validateItem (env : Env) (configEntryId configSubentryId deviceId : Upd (Option String))
    (oldConfigSubentryId : Option String := none) : M Unit := do
  let c := configEntryId.truthy
  if let some cid := c then
    if (env.configEntry cid).isNone then
      throw (.valueError s!"Can't link entity to unknown config entry {cid}")
  if c.isSome && (truthy oldConfigSubentryId).isSome && configSubentryId.isUndefined then
    throw (.valueError "Can't change config entry without changing subentry")
  if let some cid := c then
    if let some sid := configSubentryId.truthy then
      match env.configEntry cid with
      | none => throw (.valueError s!"Config entry {cid} has no subentry {sid}")
      | some (_, _, subs) =>
        if !subs.contains sid then throw (.valueError s!"Config entry {cid} has no subentry {sid}")
  if let some d := deviceId.truthy then
    if !env.deviceExists d then throw (.valueError s!"Device {d} does not exist")

/-- `_ignore_composite_device_id`: a composite device id is dropped
(`UNDEFINED`: keep the current link). -/
def ignoreCompositeDeviceId (env : Env) (deviceId : Upd (Option String)) : Upd (Option String) :=
  match deviceId.truthy with
  | none => deviceId
  | some d => if env.isComposite d then .undefined else deviceId

/-- `async_validate_entity_id` (`probatio.Invalid` becomes `RegErr.invalid`) -/
def validateEntityId (r : Registry) (entityIdOrUuid : String) : M String :=
  if validEntityId entityIdOrUuid then pure entityIdOrUuid
  else match r.entities.getEntry entityIdOrUuid with
    | none => throw (.invalid s!"Unknown entity registry entry {entityIdOrUuid}")
    | some e => pure e.entityId

/-- `async_resolve_entity_id` -/
def resolveEntityId (r : Registry) (entityIdOrUuid : String) : Option String :=
  if validEntityId entityIdOrUuid then some entityIdOrUuid
  else (r.entities.getEntry entityIdOrUuid).map (·.entityId)

/-- `async_validate_entity_ids` -/
def validateEntityIds (r : Registry) (items : List String) : M (List String) :=
  items.mapM (validateEntityId r)

/-! ## removal -/

/-- `async_remove`: an id that is not registered is ignored; otherwise the
entry leaves the registry and a `DeletedRegistryEntry` is kept under
`(domain, platform, unique_id)`, orphaned (timestamped `now`) when it had no
config entry. -/
def remove (r : Registry) (now : Nat) (entityId : String) : Registry :=
  match r.entities.get? entityId with
  | none => r
  | some e =>
    let del : Deleted :=
      { entityId, uniqueId := e.uniqueId, platform := e.platform, aliases := e.aliases
        areaId := e.areaId, categories := e.categories, configEntryId := e.configEntryId
        configSubentryId := e.configSubentryId, deviceClass := e.deviceClass
        disabledBy := .val e.disabledBy, hiddenBy := .val e.hiddenBy, icon := e.icon
        id := e.id, labels := e.labels, name := e.name, options := .val e.options
        orphanedTimestamp := if (truthy e.configEntryId).isSome then none else some now }
    { r with entities := r.entities.delItem entityId, deleted := assocSet r.deleted e.key del }

/-! ## update -/

/-- The keyword arguments of `_async_update_entity`. -/
structure UpdateArgs where
  aliases : Upd (List Alias) := .undefined
  areaId : Upd (Option String) := .undefined
  categories : Upd (List (String × String)) := .undefined
  capabilities : Upd (Option Json) := .undefined
  configEntryId : Upd (Option String) := .undefined
  configSubentryId : Upd (Option String) := .undefined
  deviceClass : Upd (Option String) := .undefined
  deviceId : Upd (Option String) := .undefined
  disabledBy : Upd (Option Disabler) := .undefined
  entityCategory : Upd (Option String) := .undefined
  hiddenBy : Upd (Option Hider) := .undefined
  icon : Upd (Option String) := .undefined
  hasEntityName : Upd Bool := .undefined
  labels : Upd (List String) := .undefined
  name : Upd (Option String) := .undefined
  newEntityId : Upd String := .undefined
  newUniqueId : Upd String := .undefined
  objectIdBase : Upd (Option String) := .undefined
  options : Upd (List (String × Json)) := .undefined
  originalDeviceClass : Upd (Option String) := .undefined
  originalIcon : Upd (Option String) := .undefined
  originalName : Upd (Option String) := .undefined
  originalNameUnprefixed : Upd (Option String) := .undefined
  platform : Upd String := .undefined
  suggestedObjectId : Upd (Option String) := .undefined
  supportedFeatures : Upd Nat := .undefined
  translationKey : Upd (Option String) := .undefined
  unitOfMeasurement : Upd (Option String) := .undefined

/-- `value is not UNDEFINED and value != old`, with the equality the field
has in Python. -/
def updChanged {α : Type} (eq : α → α → Bool) : Upd α → α → Option α
  | .undefined, _ => none
  | .val v, old => if eq v old then none else some v

/-- The checks `_async_update_entity` makes on `new_entity_id`, in order. -/
def checkNewEntityId (env : Env) (r : Registry) (entityId newEntityId : String) : M Unit := do
  if !(← entityIdAvailable env r newEntityId) then
    throw (.valueError "Entity with this ID is already registered")
  if !validEntityId newEntityId then throw (.valueError "Invalid entity ID")
  if (splitEntityId newEntityId).map (·.1) != (splitEntityId entityId).map (·.1) then
    throw (.valueError "New entity ID should be same domain")

/-- The `disabled_by` that follows a config entry change, when `disabled_by`
itself was not given (`new_values["disabled_by"]`). -/
def configEntryDisabledBy (env : Env) (old : Entry) (configEntryId : Option String) :
    M (Option (Option Disabler)) :=
  match truthy configEntryId with
  | some cid =>
    match env.configEntry cid with
    | none => throw .attributeError
    | some (cfgDisabled, _, _) =>
      if cfgDisabled then
        pure (if old.disabledBy.isNone then some (some .configEntry) else none)
      else pure (if old.disabledBy == some .configEntry then some none else none)
  | none => pure (if old.disabledBy == some .configEntry then some none else none)

/-- `EntityRegistry._async_update_entity`. Returns the registry and the new
entry (the old one when nothing changed). -/
def updateEntityCore (env : Env) (r : Registry) (entityId : String) (a : UpdateArgs) :
    M (Registry × Entry) := do
  let some old := r.entities.get? entityId | throw (.keyError entityId)
  let deviceId := ignoreCompositeDeviceId env a.deviceId
  let cAliases := updChanged (· == ·) a.aliases old.aliases
  let cArea := updChanged (· == ·) a.areaId old.areaId
  let cCategories := updChanged dictEq a.categories old.categories
  let cCapabilities := updChanged (· == ·) a.capabilities old.capabilities
  let cConfigEntry := updChanged (· == ·) a.configEntryId old.configEntryId
  let cConfigSub := updChanged (· == ·) a.configSubentryId old.configSubentryId
  let cDeviceClass := updChanged (· == ·) a.deviceClass old.deviceClass
  let cDevice := updChanged (· == ·) deviceId old.deviceId
  let cDisabled := updChanged (· == ·) a.disabledBy old.disabledBy
  let cCategory := updChanged (· == ·) a.entityCategory old.entityCategory
  let cHidden := updChanged (· == ·) a.hiddenBy old.hiddenBy
  let cIcon := updChanged (· == ·) a.icon old.icon
  let cHasName := updChanged (· == ·) a.hasEntityName old.hasEntityName
  let cLabels := updChanged setEq a.labels old.labels
  let cName := updChanged (· == ·) a.name old.name
  let cObjectIdBase := updChanged (· == ·) a.objectIdBase old.objectIdBase
  let cOptions := updChanged dictEq a.options old.options
  let cOrigDeviceClass := updChanged (· == ·) a.originalDeviceClass old.originalDeviceClass
  let cOrigIcon := updChanged (· == ·) a.originalIcon old.originalIcon
  let cOrigName := updChanged (· == ·) a.originalName old.originalName
  let cOunp := updChanged (· == ·) a.originalNameUnprefixed old.originalNameUnprefixed
  let cPlatform := updChanged (· == ·) a.platform old.platform
  let cSuggested := updChanged (· == ·) a.suggestedObjectId old.suggestedObjectId
  let cFeatures := updChanged (· == ·) a.supportedFeatures old.supportedFeatures
  let cTranslation := updChanged (· == ·) a.translationKey old.translationKey
  let cUnit := updChanged (· == ·) a.unitOfMeasurement old.unitOfMeasurement
  let anyChanged := cAliases.isSome || cArea.isSome || cCategories.isSome || cCapabilities.isSome ||
    cConfigEntry.isSome || cConfigSub.isSome || cDeviceClass.isSome || cDevice.isSome ||
    cDisabled.isSome || cCategory.isSome || cHidden.isSome || cIcon.isSome || cHasName.isSome ||
    cLabels.isSome || cName.isSome || cObjectIdBase.isSome || cOptions.isSome ||
    cOrigDeviceClass.isSome || cOrigIcon.isSome || cOrigName.isSome || cOunp.isSome ||
    cPlatform.isSome || cSuggested.isSome || cFeatures.isSome || cTranslation.isSome || cUnit.isSome
  -- Only validate if data has changed
  if anyChanged || !a.newUniqueId.isUndefined then
    validateItem env a.configEntryId a.configSubentryId deviceId old.configSubentryId
  let configDisabled : Option (Option Disabler) ←
    if a.disabledBy.isUndefined && !a.configEntryId.isUndefined then
      configEntryDisabledBy env old a.configEntryId.noneIfUndefined
    else pure none
  let mut newEntityId := entityId
  if let .val n := a.newEntityId then
    if n != old.entityId then
      checkNewEntityId env r entityId n
      newEntityId := n
  let mut newUnique : Option String := none
  if let .val u := a.newUniqueId then
    if let some conflict := truthy (r.getEntityId old.domain old.platform u) then
      throw (.valueError s!"Unique id '{u}' is already in use by '{conflict}'")
    newUnique := some u
  if !(anyChanged || configDisabled.isSome || newEntityId != old.entityId || newUnique.isSome) then
    return (r, old)
  let cOunp' : Option (Option String) ←
    if a.originalNameUnprefixed.isUndefined &&
        (!a.originalName.isUndefined || !deviceId.isUndefined || !a.hasEntityName.isUndefined) then
      let did := match deviceId with | .val v => v | .undefined => old.deviceId
      let hen := match a.hasEntityName with | .val v => v | .undefined => old.hasEntityName
      let on := match a.originalName with | .val v => v | .undefined => old.originalName
      pure (some (← unprefixOriginalName env on hen did))
    else pure cOunp
  let new : Entry :=
    { old with
      aliases := cAliases.getD old.aliases
      areaId := cArea.getD old.areaId
      categories := cCategories.getD old.categories
      capabilities := cCapabilities.getD old.capabilities
      configEntryId := cConfigEntry.getD old.configEntryId
      configSubentryId := cConfigSub.getD old.configSubentryId
      deviceClass := cDeviceClass.getD old.deviceClass
      deviceId := cDevice.getD old.deviceId
      disabledBy := (configDisabled.orElse fun _ => cDisabled).getD old.disabledBy
      entityCategory := cCategory.getD old.entityCategory
      hiddenBy := cHidden.getD old.hiddenBy
      icon := cIcon.getD old.icon
      hasEntityName := cHasName.getD old.hasEntityName
      labels := cLabels.getD old.labels
      name := cName.getD old.name
      objectIdBase := cObjectIdBase.getD old.objectIdBase
      options := cOptions.getD old.options
      originalDeviceClass := cOrigDeviceClass.getD old.originalDeviceClass
      originalIcon := cOrigIcon.getD old.originalIcon
      originalName := cOrigName.getD old.originalName
      originalNameUnprefixed := cOunp'.getD old.originalNameUnprefixed
      platform := cPlatform.getD old.platform
      suggestedObjectId := cSuggested.getD old.suggestedObjectId
      supportedFeatures := cFeatures.getD old.supportedFeatures
      translationKey := cTranslation.getD old.translationKey
      unitOfMeasurement := cUnit.getD old.unitOfMeasurement
      entityId := newEntityId
      uniqueId := newUnique.getD old.uniqueId
      previousUniqueId := if newUnique.isSome then some old.uniqueId else old.previousUniqueId }
  -- Only user edits are rejected, integration updates surface as a repair issue
  if (cArea.isSome || cName.isSome) && (← hasOwnAreaWithoutOwnName env new) then
    throw (.valueError
      "An entity without a name of its own cannot have an area of its own, set the area on its device instead")
  let ents := if newEntityId != old.entityId then r.entities.delItem old.entityId else r.entities
  return ({ r with entities := ents.setItem newEntityId new }, new)

/-- `async_update_entity`: the public signature, which does not take
`object_id_base`, `options`, `original_name_unprefixed`, `platform` or
`suggested_object_id`. -/
def updateEntity (env : Env) (r : Registry) (entityId : String) (a : UpdateArgs) :
    M (Registry × Entry) :=
  updateEntityCore env r entityId
    { a with objectIdBase := .undefined, options := .undefined, originalNameUnprefixed := .undefined
             platform := .undefined, suggestedObjectId := .undefined }

/-- `async_update_entity_platform` -/
def updateEntityPlatform (env : Env) (r : Registry) (entityId newPlatform : String)
    (newConfigEntryId : Upd String := .undefined) (newConfigSubentryId : Upd String := .undefined)
    (newUniqueId : Upd String := .undefined) (newDeviceId : Upd (Option String) := .undefined) :
    M (Registry × Entry) := do
  if env.entitySources.contains entityId then
    throw (.valueError "Only entities that haven't been loaded can be migrated")
  let some old := r.entities.get? entityId | throw (.keyError entityId)
  if newConfigEntryId.isUndefined && old.configEntryId.isSome then
    throw (.valueError
      s!"new_config_entry_id required because {entityId} is already linked to a config entry")
  let opt : Upd String → Upd (Option String)
    | .undefined => .undefined
    | .val s => .val (some s)
  updateEntityCore env r entityId
    { newUniqueId, configEntryId := opt newConfigEntryId, configSubentryId := opt newConfigSubentryId
      deviceId := newDeviceId, platform := .val newPlatform }

/-- `async_update_entity_options`: the options of one domain, `None` removes
them. -/
def updateEntityOptions (env : Env) (r : Registry) (entityId domain : String)
    (options : Option Json) : M (Registry × Entry) := do
  let some old := r.entities.get? entityId | throw (.keyError entityId)
  let kept := old.options.filter (·.1 != domain)
  let newOptions := match options with
    | some o => assocSet kept domain o
    | none => kept
  updateEntityCore env r entityId { options := .val newOptions }

/-- `async_update_settings`: returns the registry with the new settings. -/
def updateSettings (r : Registry) (entityIdParts : Upd (Option (List EntityNamePart))) : Registry :=
  match entityIdParts with
  | .undefined => r
  | .val p => { r with entityIdParts := p }

/-! ## `async_get_or_create` -/

/-- The keyword arguments of `async_get_or_create` that describe the entry
(`get_initial_options` is not modelled). `configEntry` is the config entry's
id (`ConfigEntry.entry_id`), read back through `Env.configEntry`. -/
structure CreateArgs where
  objectIdBase : Upd (Option String) := .undefined
  suggestedObjectId : Upd (Option String) := .undefined
  disabledBy : Option Disabler := none
  hiddenBy : Option Hider := none
  capabilities : Upd (Option Json) := .undefined
  configEntry : Upd (Option String) := .undefined
  configSubentryId : Upd (Option String) := .undefined
  deviceId : Upd (Option String) := .undefined
  entityCategory : Upd (Option String) := .undefined
  hasEntityName : Upd Bool := .undefined
  originalDeviceClass : Upd (Option String) := .undefined
  originalIcon : Upd (Option String) := .undefined
  originalName : Upd (Option String) := .undefined
  supportedFeatures : Upd (Option Nat) := .undefined
  translationKey : Upd (Option String) := .undefined
  unitOfMeasurement : Upd (Option String) := .undefined

/-- What a deleted entry hands to the entry created in its place (`async_get_or_create`,
the `deleted_entity is not None` branch), or the defaults when there is none. -/
structure Restore where
  aliases : List Alias
  areaId : Option String
  categories : List (String × String)
  deviceClass : Option String
  disabledBy : Option Disabler
  hiddenBy : Option Hider
  icon : Option String
  labels : List String
  name : Option String
  options : List (String × Json)
  /-- the deleted entry's entity id, when it is available again -/
  entityId : Option String
  id : String

/-- `disabled_by` of a restored entry, adjusted to the state of the config entry
(`config_entry` given and not `UNDEFINED`: `cfg`). -/
def restoredDisabledBy (cfg : Option (Bool × Bool × List String)) (db : Option Disabler) :
    Option Disabler :=
  match cfg with
  | some (cfgDisabled, _, _) =>
    if cfgDisabled then (if db.isNone then some .configEntry else db)
    else if db == some .configEntry then none else db
  | none => if db == some .configEntry then none else db

/-- The deleted-entry branch of `async_get_or_create` as a function of the deleted
entry and of whether its entity id is available again. -/
def restoreDeleted (cfg : Option (Bool × Bool × List String)) (a : CreateArgs) (newId : String)
    (deletedAvail : Bool) : Option Deleted → Restore
  | none =>
    { aliases := [.computed], areaId := none, categories := [], deviceClass := none
      disabledBy := a.disabledBy, hiddenBy := a.hiddenBy, icon := none, labels := [], name := none
      options := [], entityId := none, id := newId }
  | some d =>
    { aliases := d.aliases, areaId := d.areaId, categories := d.categories
      deviceClass := d.deviceClass
      disabledBy := match d.disabledBy with
        | .val db => restoredDisabledBy cfg db
        | .undefined => a.disabledBy
      hiddenBy := match d.hiddenBy with | .val hb => hb | .undefined => a.hiddenBy
      icon := d.icon, labels := d.labels, name := d.name
      options := match d.options with | .val o => o | .undefined => []
      entityId := if deletedAvail then some d.entityId else none
      id := d.id }

/-- The `RegistryEntry(...)` that `async_get_or_create` builds. -/
def newEntry (a : CreateArgs) (rs : Restore) (entityId uniqueId platform : String)
    (configEntryId : Upd (Option String)) (supportedFeatures : Upd Nat)
    (deviceId : Option String) (hasEntityName : Bool)
    (originalNameUnprefixed : Option String) (disabledBy : Option Disabler) : Entry :=
  { entityId, uniqueId, platform, aliases := rs.aliases, areaId := rs.areaId
    categories := rs.categories, capabilities := a.capabilities.noneIfUndefined
    configEntryId := configEntryId.noneIfUndefined
    configSubentryId := a.configSubentryId.noneIfUndefined
    deviceClass := rs.deviceClass, deviceId, disabledBy
    entityCategory := a.entityCategory.noneIfUndefined
    hasEntityName, hiddenBy := rs.hiddenBy, icon := rs.icon, id := rs.id, labels := rs.labels
    name := rs.name, objectIdBase := a.objectIdBase.noneIfUndefined, options := rs.options
    originalDeviceClass := a.originalDeviceClass.noneIfUndefined
    originalIcon := a.originalIcon.noneIfUndefined
    originalName := a.originalName.noneIfUndefined, originalNameUnprefixed
    suggestedObjectId := a.suggestedObjectId.noneIfUndefined
    supportedFeatures := (match supportedFeatures with | .val n => n | .undefined => 0)
    translationKey := a.translationKey.noneIfUndefined
    unitOfMeasurement := a.unitOfMeasurement.noneIfUndefined }

/-- `self._entity_id_available(deleted_entity.entity_id)` -/
def deletedAvailable (env : Env) (r : Registry) : Option Deleted → M Bool
  | some d => entityIdAvailable env r d.entityId
  | none => pure false

/-- `if entity_id is None: entity_id = self._async_generate_entity_id(...)` -/
def entityIdForNew (env : Env) (r : Registry) (restored : Option String) (areaId deviceId : Option String)
    (domain : String) (hasEntityName : Bool) (name objectIdBase : Option String) (platform : String)
    (suggestedObjectId : Option String) (uniqueId : String) : M String :=
  match restored with
  | some e => pure e
  | none =>
    generateEntityIdFor env r areaId none deviceId domain hasEntityName name objectIdBase platform
      none suggestedObjectId uniqueId

/-- The creation path of `async_get_or_create`: the entity is not registered yet. A deleted
entry under the same `(domain, platform, unique_id)` is popped and restores its data. -/
def createEntity (env : Env) (r : Registry) (domain platform uniqueId : String) (a : CreateArgs)
    (configEntryId : Upd (Option String)) (supportedFeatures : Upd Nat) (newId : String) :
    M (Registry × Entry) := do
  let deviceId := ignoreCompositeDeviceId env a.deviceId
  validateItem env configEntryId a.configSubentryId deviceId
  let deletedKey := (domain, platform, uniqueId)
  let deleted := assocGet r.deleted deletedKey
  let r := { r with deleted := assocDel r.deleted deletedKey }
  -- the config entry as `config_entry and config_entry is not UNDEFINED`
  let cfg := (configEntryId.truthy).bind env.configEntry
  -- Restore entity_id if it's available
  let deletedAvail ← deletedAvailable env r deleted
  let rs := restoreDeleted cfg a newId deletedAvail deleted
  let deviceIdV := deviceId.noneIfUndefined
  let hasEntityName : Bool := match a.hasEntityName with | .val b => b | .undefined => false
  let entityIdV ←
    entityIdForNew env r rs.entityId rs.areaId deviceIdV domain hasEntityName rs.name
      a.objectIdBase.noneIfUndefined platform a.suggestedObjectId.noneIfUndefined uniqueId
  let originalNameUnprefixed ←
    unprefixOriginalName env a.originalName.noneIfUndefined hasEntityName deviceIdV
  let prefDisableNew := match cfg with | some (_, p, _) => p | none => false
  let disabledBy :=
    if rs.disabledBy.isNone && prefDisableNew then some Disabler.integration else rs.disabledBy
  let entry := newEntry a rs entityIdV uniqueId platform configEntryId supportedFeatures
    deviceIdV hasEntityName originalNameUnprefixed disabledBy
  return ({ r with entities := r.entities.setItem entityIdV entry }, entry)

/-- `EntityRegistry.async_get_or_create`. `newId` is the uuid a brand-new entry
gets (upstream draws it at random; a restored deleted entry keeps its own). -/
def getOrCreate (env : Env) (r : Registry) (domain platform uniqueId : String) (a : CreateArgs)
    (newId : String) : M (Registry × Entry) := do
  -- `config_entry_id`: `None` if there is no config entry
  let configEntryId : Upd (Option String) := a.configEntry
  -- `supported_features = supported_features or 0` (`UNDEFINED` is truthy)
  let supportedFeatures : Upd Nat :=
    match a.supportedFeatures with
    | .undefined => .undefined
    | .val none => .val 0
    | .val (some n) => .val n
  match truthy (r.getEntityId domain platform uniqueId) with
  | some entityId =>
    updateEntityCore env r entityId
      { capabilities := a.capabilities, configEntryId, configSubentryId := a.configSubentryId
        deviceId := a.deviceId, entityCategory := a.entityCategory
        hasEntityName := a.hasEntityName, objectIdBase := a.objectIdBase
        originalDeviceClass := a.originalDeviceClass, originalIcon := a.originalIcon
        originalName := a.originalName, suggestedObjectId := a.suggestedObjectId
        supportedFeatures, translationKey := a.translationKey
        unitOfMeasurement := a.unitOfMeasurement }
  | none => createEntity env r domain platform uniqueId a configEntryId supportedFeatures newId


/-! ## `async_clear_*` -/

/-- `async_clear_category_id` -/
def clearCategoryId (env : Env) (r : Registry) (scope categoryId : String) : M Registry := do
  let mut r := r
  for e in r.entities.values do
    if let some existing := truthy (assocGet e.categories scope) then
      if categoryId == existing then
        (r, _) ← updateEntity env r e.entityId { categories := .val (assocDel e.categories scope) }
  let clearDeleted (kd : (String × String × String) × Deleted) :=
    let (k, d) := kd
    let hit := match truthy (assocGet d.categories scope) with
      | some existing => categoryId == existing
      | none => false
    if hit then (k, { d with categories := assocDel d.categories scope }) else (k, d)
  return { r with deleted := r.deleted.map clearDeleted }

/-- `async_clear_label_id` -/
def clearLabelId (env : Env) (r : Registry) (labelId : String) : M Registry := do
  let mut r := r
  for e in r.entities.getEntriesForLabel labelId do
    (r, _) ← updateEntity env r e.entityId { labels := .val (e.labels.filter (· != labelId)) }
  return { r with deleted := r.deleted.map fun (k, d) =>
    if d.labels.contains labelId then (k, { d with labels := d.labels.filter (· != labelId) })
    else (k, d) }

/-- `async_clear_area_id` -/
def clearAreaId (env : Env) (r : Registry) (areaId : String) : M Registry := do
  let mut r := r
  for e in r.entities.getEntriesForAreaId areaId do
    (r, _) ← updateEntity env r e.entityId { areaId := .val none }
  return { r with deleted := r.deleted.map fun (k, d) =>
    if d.areaId == some areaId then (k, { d with areaId := none }) else (k, d) }

/-- `async_clear_config_entry` -/
def clearConfigEntry (r : Registry) (now : Nat) (configEntryId : String) : Registry :=
  let ids := (r.entities.getEntriesForConfigEntryId configEntryId).map (·.entityId)
  let r := ids.foldl (fun r id => r.remove now id) r
  { r with deleted := r.deleted.map fun (k, d) =>
    if d.configEntryId == some configEntryId then
      (k, { d with orphanedTimestamp := some now, configEntryId := none })
    else (k, d) }

/-- `async_clear_config_subentry` -/
def clearConfigSubentry (r : Registry) (now : Nat) (configEntryId configSubentryId : String) :
    Registry :=
  let ids := ((r.entities.getEntriesForConfigEntryId configEntryId).filter
    (·.configSubentryId == some configSubentryId)).map (·.entityId)
  let r := ids.foldl (fun r id => r.remove now id) r
  { r with deleted := r.deleted.map fun (k, d) =>
    if d.configSubentryId == some configSubentryId then
      (k, { d with orphanedTimestamp := some now, configEntryId := none, configSubentryId := none })
    else (k, d) }

/-- `async_purge_expired_orphaned_entities` -/
def purgeExpiredOrphanedEntities (r : Registry) (now : Nat) : Registry :=
  { r with deleted := r.deleted.filter fun (_, d) =>
    match d.orphanedTimestamp with
    | none => true
    | some t => !(t + ORPHANED_ENTITY_KEEP_SECONDS < now) }

/-! ## lookups of entries -/

/-- `async_entries_for_device` -/
def entriesForDevice (env : Env) (r : Registry) (deviceId : String)
    (includeDisabledEntities : Bool := false) : List Entry :=
  r.entities.getEntriesForDeviceId env.compositeDevices deviceId includeDisabledEntities

/-- `async_entries_for_area` -/
def entriesForArea (r : Registry) (areaId : String) : List Entry :=
  r.entities.getEntriesForAreaId areaId

/-- `async_entries_for_label` -/
def entriesForLabel (r : Registry) (labelId : String) : List Entry :=
  r.entities.getEntriesForLabel labelId

/-- `async_entries_for_config_entry` -/
def entriesForConfigEntry (r : Registry) (configEntryId : String) : List Entry :=
  r.entities.getEntriesForConfigEntryId configEntryId

/-- `async_entries_for_category` -/
def entriesForCategory (r : Registry) (scope categoryId : String) : List Entry :=
  r.entities.values.filter fun e =>
    match truthy (assocGet e.categories scope) with
    | some existing => categoryId == existing
    | none => false

/-- `async_get_effective_area_id` -/
def effectiveAreaId (env : Env) (e : Entry) : Option String :=
  if e.areaId.isSome then e.areaId
  else match e.deviceId with
    | none => none
    | some d => (env.device d).bind (·.effectiveAreaId)

/-- `async_config_entry_disabled_by_changed`: disable the entities of a
config entry that was disabled, enable those it had disabled when it is
enabled again. -/
def configEntryDisabledByChanged (env : Env) (r : Registry) (configEntryId : String)
    (configEntryDisabled : Bool) : M Registry := do
  let mut r := r
  for e in r.entriesForConfigEntry configEntryId do
    if !configEntryDisabled then
      if e.disabledBy == some .configEntry then
        (r, _) ← updateEntity env r e.entityId { disabledBy := .val none }
    else if !e.disabled then
      (r, _) ← updateEntity env r e.entityId { disabledBy := .val (some .configEntry) }
  return r

end Registry
end HALean.EntityRegistry
