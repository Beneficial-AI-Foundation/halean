/-
  `helpers/entity_registry.py`: how an entry's name is worked out (`name` vs
  `original_name`, with the device / area / floor name parts) and so what
  entity id is suggested for it.

  The device, area and floor registries are not translated. `Env` holds what
  these functions read from them as plain lookups (`dr.async_get(hass)
  .async_get(id)`, `ar.async_get(hass).async_get_area`, ...), so every result
  here is a function of those lookups.

  Text handling is ASCII only: upstream matches prefixes with `str.casefold()`,
  which for non-ASCII text can change the length (`"ß".casefold() == "ss"`),
  and upstream's loop to repair that is not translated. A name or prefix with
  a non-ASCII character is rejected (`RegErr.unsupported`) instead of
  guessed, as `slugify?` does for ids.
-/
import CODE.HALean.EntityRegistry.Entry

namespace HALean.EntityRegistry

/-- The part of a `DeviceEntry` / `ChildDeviceEntry` these functions read. -/
structure DeviceInfo where
  nameByUser : Option String := none
  name : Option String := none
  /-- `isinstance(device, dr.ChildDeviceEntry)` -/
  isChild : Bool := false
  /-- `device.next_name_part` (child devices only) -/
  nextNamePart : Option NextNamePart := none
  /-- `device.parent_device_id` (child devices only) -/
  parentDeviceId : Option String := none
  /-- `dr.async_get_effective_area_id(hass, device)` -/
  effectiveAreaId : Option String := none
  deriving Repr, Inhabited

/-- `device.name_by_user or device.name` -/
def DeviceInfo.displayName (d : DeviceInfo) : Option String :=
  match d.nameByUser with
  | some s => if s ≠ "" then some s else d.name
  | none => d.name

/-- The part of an `AreaEntry` read here. -/
structure AreaInfo where
  name : String
  floorId : Option String := none
  deriving Repr, Inhabited

/-- Everything the registry reads from the rest of Home Assistant, as lookups.
(`device`: `device_registry.async_get(id)` with default flags; `mainDevice`:
the same with `include_child_devices=False`, used for a parent device.) -/
structure Env where
  device : String → Option DeviceInfo := fun _ => none
  mainDevice : String → Option DeviceInfo := fun _ => none
  area : String → Option AreaInfo := fun _ => none
  /-- `fr.async_get(hass).async_get_floor(id).name` -/
  floorName : String → Option String := fun _ => none
  /-- `ids of the state machine's entities and reservations` (lower case):
  `hass.states.async_available(e)` is `e.lower() ∉ statesTaken`. -/
  statesTaken : List String := []
  /-- `hass.config_entries.async_get_entry(id)`: `.disabled_by` truthy,
  `.pref_disable_new_entities`, and the ids of `.subentries`. -/
  configEntry : String → Option (Bool × Bool × List String) := fun _ => none
  /-- `device_registry.async_get(id, include_composite_devices=False) is not None` -/
  deviceExists : String → Bool := fun _ => false
  /-- `device_registry.async_get(id, include_main_devices=False,
  include_child_devices=False) is not None`: a pre-migration composite device -/
  isComposite : String → Bool := fun _ => false
  /-- `async_get_devices_for_composite_device_id`, as device ids -/
  compositeDevices : String → List String := fun _ => []
  /-- `entity_sources(hass)`: the entity ids of loaded entities -/
  entitySources : List String := []

/-! ## prefix stripping -/

/-- Python `str.islower()` on ASCII text: at least one cased character and no
upper-case one. -/
def pyIsLower (cs : List Char) : Bool :=
  cs.any Char.isLower && !cs.any Char.isUpper

def isAsciiStr (s : String) : Bool := s.toList.all fun c => c.toNat < 128

/-- `_async_strip_prefix_from_entity_name` on ASCII text (where `casefold` is
`lower` and keeps lengths, so the realignment loop never runs and
`prefix_diff` is `0`, or the `startswith` test has already failed). -/
def stripPrefixAscii (entityName pfx : String) : Option String :=
  -- `if not entity_name or not pfx: return None` is the caller's test
  let prefixLower : List Char := pfx.toList.map Char.toLower
  let prefixLen := prefixLower.length
  let name := entityName.toList
  let candidate := name.take prefixLen
  let truePrefixLen := candidate.length
  let candidate := candidate.map Char.toLower
  if !(prefixLower.isPrefixOf candidate) then none
  else
    let newName : List Char := (name.drop truePrefixLen).dropWhile
      (fun c => c == ' ' || c == '-' || c == ':')
    if newName.isEmpty then some ""
    else if newName.length == name.length - truePrefixLen then none
    else
      let firstWord := newName.takeWhile (· != ' ')
      if !pyIsLower firstWord then some (String.ofList newName)
      else some (String.ofList (newName.head!.toUpper :: newName.tail))

/-- `_async_strip_prefix_from_entity_name(entity_name, pfx)` -/
def stripPrefix (entityName pfx : Option String) : M (Option String) :=
  match entityName, pfx with
  | some n, some p =>
    if n.isEmpty || p.isEmpty then pure none
    else if !isAsciiStr n || !isAsciiStr p then
      throw (.unsupported "casefold of non-ASCII text")
    else pure (stripPrefixAscii n p)
  | _, _ => pure none

/-- `_unprefix_original_name` -/
def unprefixOriginalName (env : Env) (originalName : Option String) (hasEntityName : Bool)
    (deviceId : Option String) : M (Option String) :=
  if hasEntityName then pure none
  else match deviceId with
  | none => pure none
  | some id =>
    match env.device id with
    | none => pure none
    | some d => stripPrefix originalName d.displayName

/-- `async_get_unprefixed_name` -/
def getUnprefixedName (env : Env) (e : Entry) : M String :=
  match e.name with
  | some name =>
    match e.nextNamePart, e.deviceId with
    | some .device, some id =>
      match env.device id with
      | some d => do
        match ← stripPrefix (some name) d.displayName with
        | some u => pure u
        | none => pure name
      | none => pure name
    | _, _ => pure name
  | none =>
    match e.originalNameUnprefixed with
    | some u => pure u
    | none => pure (e.originalName.getD "")

/-- `_has_own_area_without_own_name` -/
def hasOwnAreaWithoutOwnName (env : Env) (e : Entry) : M Bool := do
  if e.areaId.isSome && e.deviceId.isSome then
    pure ((← getUnprefixedName env e).isEmpty)
  else pure false

/-! ## the full name -/

/-- The keyword arguments of `_async_get_full_entity_name`. -/
structure FullNameArgs where
  areaId : Option String
  deviceId : Option String
  fallback : String
  hasEntityName : Bool
  name : Option String
  nextNamePart : Option NextNamePart
  originalName : Option String
  originalNameUnprefixed : Upd (Option String) := .undefined
  overriddenName : Option String := none
  parts : List EntityNamePart
  unprefixName : Bool := false
  useLegacyNaming : Bool := false
  useNextNamePart : Bool := true

/-- `_async_get_full_entity_name`: `" ".join` of the name parts, else the
fallback when that is empty. -/
def getFullEntityName (env : Env) (a : FullNameArgs) : M String := do
  let fullName ←
    if a.name.isNone && a.overriddenName.isSome then pure (a.overriddenName.getD "")
    else if !a.useLegacyNaming || (a.name.getD "").isEmpty then do
      let mut rawDeviceName : Option String := none
      let mut deviceName : Option String := none
      let mut parentDeviceName : Option String := none
      let mut areaId := a.areaId
      match a.deviceId with
      | none => pure ()
      | some did =>
        match env.device did with
        | none => pure ()
        | some device =>
          rawDeviceName := device.displayName
          if !a.useNextNamePart || a.nextNamePart == some .device then
            deviceName := rawDeviceName
            if a.parts.contains .parentDevice && device.isChild &&
                (!a.useNextNamePart || device.nextNamePart == some .parentDevice) then
              match device.parentDeviceId.bind env.mainDevice with
              | some parent => parentDeviceName := parent.displayName
              | none => pure ()
          if areaId.isNone then areaId := device.effectiveAreaId
      let mut areaName : Option String := none
      let mut floorName : Option String := none
      if a.parts.contains .area || a.parts.contains .floor then
        match areaId.bind env.area with
        | some area =>
          areaName := some area.name
          if a.parts.contains .floor then
            match area.floorId.bind env.floorName with
            | some fn => floorName := some fn
            | none => pure ()
        | none => pure ()
      let mut entityName := a.name
      let mut ounp := a.originalNameUnprefixed
      if entityName.isNone then
        if ounp.isUndefined then
          ounp := .val (← if !a.hasEntityName then stripPrefix a.originalName rawDeviceName
                          else pure none)
        let o := ounp.noneIfUndefined
        entityName := if o.isSome then o else a.originalName
      else if a.unprefixName then
        match ← stripPrefix a.name rawDeviceName with
        | some u => entityName := some u
        | none => pure ()
      let partName : EntityNamePart → Option String
        | .area => areaName
        | .device => deviceName
        | .entity => entityName
        | .floor => floorName
        | .parentDevice => parentDeviceName
      let names := a.parts.filterMap fun p => (partName p).filter (· ≠ "")
      pure (" ".intercalate names)
    else pure (a.name.getD "")
  if fullName.isEmpty then pure a.fallback else pure fullName

/-- `async_get_legacy_friendly_name` -/
def getLegacyFriendlyName (env : Env) (e : Entry) (originalName : Upd (Option String) := .undefined) :
    M String :=
  let (on, ounp) : Option String × Upd (Option String) :=
    match originalName with
    | .undefined => (e.originalName, .val e.originalNameUnprefixed)
    | .val o => if o == e.originalName then (e.originalName, .val e.originalNameUnprefixed)
                else (o, .undefined)
  getFullEntityName env
    { areaId := e.areaId, deviceId := e.deviceId, fallback := "", hasEntityName := e.hasEntityName
      name := e.name, nextNamePart := e.nextNamePart, originalName := on
      originalNameUnprefixed := ounp, parts := [.device, .entity]
      useLegacyNaming := true, useNextNamePart := false }

/-- `async_get_full_entity_name` -/
def getFullEntityNameOf (env : Env) (e : Entry) : M String :=
  getFullEntityName env
    { areaId := e.areaId, deviceId := e.deviceId, fallback := "", hasEntityName := e.hasEntityName
      name := e.name, nextNamePart := e.nextNamePart, originalName := e.originalName
      originalNameUnprefixed := .val e.originalNameUnprefixed
      parts := [.parentDevice, .device, .entity]
      useLegacyNaming := true, useNextNamePart := true }

/-- `async_get_entity_aliases`: `COMPUTED_NAME` becomes the full name, every
alias is `.strip()`ped. -/
def getEntityAliases (env : Env) (e : Entry) (allowEmpty : Bool := true) : M (List String) := do
  let aliases := if e.aliases.isEmpty then (if allowEmpty then [] else [Alias.computed]) else e.aliases
  aliases.mapM fun a => do
    let s ← match a with
      | .computed => getFullEntityNameOf env e
      | .str s => pure s
    pure (String.ofList (HALean.Template.stripPy s.toList))

end HALean.EntityRegistry
