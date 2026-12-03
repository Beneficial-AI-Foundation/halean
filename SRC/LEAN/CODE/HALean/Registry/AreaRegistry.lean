/-
  The area registry: `homeassistant/helpers/area_registry.py`
  (`AreaEntry`, `AreaRegistryItems` with its label, floor and alias indices,
  `AreaRegistry`: lookup, get-or-create, create, update, delete, reorder, the
  two sensor-entity validations, `async_entries_for_floor/label`).

  Pure model on `NNItems` (`NameRegistry.lean`). The two `_validate_*_entity`
  checks read `hass.states`; they take the entity's state as a function
  (`States`) and raise the same `ValueError`s.

  Left out: the `Store` (load, save, migration, `_data_to_save`),
  `async_schedule_save`, the `EVENT_AREA_REGISTRY_UPDATED` events,
  `verify_event_loop_thread`, the `singleton`/`hass.data` plumbing,
  `AreaEntry.json_fragment`, the cleanup listeners
  (`_async_setup_cleanup`: a removed floor or label updates its areas), and the
  coupling to the device and entity registries in `async_delete`
  (`async_clear_area_id`). `utcnow()` is the `now` argument.
-/
import CODE.HALean.Registry.NameRegistry

namespace HALean.Registry
open HALean (Millis)

/-- `AreaEntry` (`labels` defaults to the empty set upstream; `create` fills
every field). -/
structure AreaEntry extends NNBase where
  aliases : StrSet
  floorId : Option String
  humidityEntityId : Option String
  icon : Option String
  id : String
  labels : StrSet := []
  picture : Option String
  temperatureEntityId : Option String

instance : NNEntry AreaEntry := ⟨AreaEntry.toNNBase⟩

/-- `AreaRegistryItems`: the base container plus `_labels_index`,
`_floors_index` and `_aliases_index` (each `defaultdict(dict)`: value -> keys). -/
structure AreaItems extends NNItems AreaEntry where
  labelsIndex : PyDict (PyDict Bool) := []
  floorsIndex : PyDict (PyDict Bool) := []
  aliasesIndex : PyDict (PyDict Bool) := []

/-- What `hass.states.get(entity_id)` gives the validations: the state's
`domain` and its `device_class` attribute (`none`: no such attribute). -/
structure EntityInfo where
  domain : String
  deviceClass : Option String

/-- `hass.states.get` -/
abbrev States := String → Option EntityInfo

/-- `_validate_temperature_entity` / `_validate_humidity_entity`: `kind` is
`"temperature"` or `"humidity"` (the `SensorDeviceClass` value and the word in
the message). -/
def validateSensorEntity (kind : String) (states : States) (entityId : String) :
    Except RegError Unit :=
  match states entityId with
  | none => throw (.valueError s!"Entity {entityId} does not exist")
  | some st =>
    if st.domain != "sensor" || st.deviceClass != some kind then
      throw (.valueError s!"Entity {entityId} is not a {kind} sensor")
    else pure ()

def validateTemperatureEntity := validateSensorEntity "temperature"
def validateHumidityEntity := validateSensorEntity "humidity"

namespace AreaItems

/-- `AreaRegistryItems._index_entry`: base index, then the floor, the labels,
the (normalized) aliases. -/
def index (s : AreaItems) (key : String) (e : AreaEntry) : AreaItems :=
  let s := { s with toNNItems := s.toNNItems.indexBase key e }
  let floors := match e.floorId with
    | some f => indexEntryValue key f s.floorsIndex
    | none => s.floorsIndex
  let labels := List.foldl (fun idx l => indexEntryValue key l idx) s.labelsIndex (dedup e.labels)
  let aliases := List.foldl (fun idx a => indexEntryValue key a idx) s.aliasesIndex
    (dedup (e.aliases.map normalizeName))
  { s with floorsIndex := floors, labelsIndex := labels, aliasesIndex := aliases }

/-- `AreaRegistryItems._unindex_entry`: the base class first, then aliases,
labels and the floor of the old entry (upstream guards the alias and label
loops with `if aliases := entry.aliases:` / `if labels := entry.labels:`; an
empty set loops zero times, so the guards change nothing and are left out). The floor is dropped only if
`floor_id` is truthy (`if floor_id := entry.floor_id`), so a floor id of `""`,
which `_index_entry` indexes (it tests `is not None`), is never unindexed. -/
def unindex (s : AreaItems) (key : String) (repl : Option AreaEntry) :
    Except RegError AreaItems := do
  let nn ← s.toNNItems.unindexBase key repl
  let s := { s with toNNItems := nn }
  let some entry := s.data.get? key | throw (.keyError key)
  let aliases ← List.foldlM (fun idx a => unindexEntryValue key a idx) s.aliasesIndex
    (dedup (entry.aliases.map normalizeName))
  let labels ← List.foldlM (fun idx l => unindexEntryValue key l idx) s.labelsIndex
    (dedup entry.labels)
  let floors ←
    match entry.floorId with
    | some f => if f != "" then unindexEntryValue key f s.floorsIndex else pure s.floorsIndex
    | none => pure s.floorsIndex
  pure { s with aliasesIndex := aliases, labelsIndex := labels, floorsIndex := floors }

def ops : ItemOps AreaItems AreaEntry where
  data := (·.data)
  withData := fun s d => { s with data := d }
  unindex := unindex
  index := index

/-- `items[key] = entry` -/
def setItem (s : AreaItems) (key : String) (e : AreaEntry) : Except RegError AreaItems :=
  ops.setItem s key e

/-- `del items[key]` -/
def delItem (s : AreaItems) (key : String) : Except RegError AreaItems :=
  ops.delItem s key

/-- `[data[key] for key in index.get(value, ())]`: `data[key]` is a `KeyError`
for a key the index holds but the data does not. -/
def entriesOf (s : AreaItems) (index : PyDict (PyDict Bool)) (value : String) :
    Except RegError (List AreaEntry) :=
  entriesOfKeys s.data ((index.get? value).getD []).keys

/-- `get_areas_for_label` -/
def getAreasForLabel (s : AreaItems) (label : String) : Except RegError (List AreaEntry) :=
  s.entriesOf s.labelsIndex label

/-- `get_areas_for_floor` -/
def getAreasForFloor (s : AreaItems) (floor : String) : Except RegError (List AreaEntry) :=
  s.entriesOf s.floorsIndex floor

/-- `get_areas_for_alias` -/
def getAreasForAlias (s : AreaItems) (alias : String) : Except RegError (List AreaEntry) :=
  s.entriesOf s.aliasesIndex (normalizeName alias)

end AreaItems

abbrev AreaRegistry := AreaItems

namespace AreaRegistry

/-- `async_get_area` -/
def getArea (r : AreaRegistry) (areaId : String) : Option AreaEntry := r.data.get? areaId

/-- `async_get_area_by_name` -/
def getAreaByName (r : AreaRegistry) (name : String) : Option AreaEntry :=
  r.toNNItems.getByName name

/-- `async_get_areas_by_alias` -/
def getAreasByAlias (r : AreaRegistry) (alias : String) : Except RegError (List AreaEntry) :=
  r.getAreasForAlias alias

/-- `async_list_areas` -/
def listAreas (r : AreaRegistry) : List AreaEntry := r.data.values

/-- `async_entries_for_floor` -/
def entriesForFloor (r : AreaRegistry) (floorId : String) : Except RegError (List AreaEntry) :=
  r.getAreasForFloor floorId

/-- `async_entries_for_label` -/
def entriesForLabel (r : AreaRegistry) (labelId : String) : Except RegError (List AreaEntry) :=
  r.getAreasForLabel labelId

/-- `_generate_id` -/
def generateId (r : AreaRegistry) (name : String) : Except RegError String :=
  generateIdFromName r.data name

/-- `async_create`: the name check, then the humidity and temperature
validations, then the id. -/
def create (r : AreaRegistry) (states : States) (name : String)
    (aliases : Option StrSet := none) (floorId : Option String := none)
    (humidityEntityId : Option String := none) (icon : Option String := none)
    (labels : Option StrSet := none) (picture : Option String := none)
    (temperatureEntityId : Option String := none) (now : Millis) :
    Except RegError (AreaRegistry × AreaEntry) := do
  if let some area := r.getAreaByName name then
    throw (.valueError s!"The name {name} ({area.normalizedName}) is already in use")
  if let some e := humidityEntityId then validateHumidityEntity states e
  if let some e := temperatureEntityId then validateTemperatureEntity states e
  let id ← r.generateId name
  let area : AreaEntry :=
    { aliases := aliases.getD [], floorId := floorId, humidityEntityId := humidityEntityId,
      icon := icon, id := id, labels := labels.getD [], name := name, picture := picture,
      temperatureEntityId := temperatureEntityId, createdAt := now, modifiedAt := now }
  let r ← r.setItem id area
  pure (r, area)

/-- `async_get_or_create` -/
def getOrCreate (r : AreaRegistry) (states : States) (name : String) (now : Millis) :
    Except RegError (AreaRegistry × AreaEntry) :=
  match r.getAreaByName name with
  | some area => pure (r, area)
  | none => r.create states name (now := now)

/-- `async_delete`, without clearing the area from the device and entity
registries (not modelled): `del self.areas[area_id]`. -/
def delete (r : AreaRegistry) (areaId : String) : Except RegError AreaRegistry :=
  r.delItem areaId

/-- The two validations of `_async_update`: the humidity entity, then the
temperature entity, each only for a new `Some` value that differs from the old
one. -/
def validateUpdate (states : States) (old : AreaEntry) (humidityEntityId temperatureEntityId : Upd (Option String)) :
    Except RegError Unit := do
  if humidityEntityId.differs old.humidityEntityId (· == ·) then
    if let .set (some e) := humidityEntityId then validateHumidityEntity states e
  if temperatureEntityId.differs old.temperatureEntityId (· == ·) then
    if let .set (some e) := temperatureEntityId then validateTemperatureEntity states e

/-- `_async_update` (`async_update` also fires the update event, not modelled).
The humidity and temperature validations run, in that order, only for a new
`Some` value that differs from the old one, before the name is considered. -/
def update (r : AreaRegistry) (states : States) (areaId : String)
    (aliases : Upd StrSet := .keep) (floorId : Upd (Option String) := .keep)
    (humidityEntityId : Upd (Option String) := .keep) (icon : Upd (Option String) := .keep)
    (labels : Upd StrSet := .keep) (name : Upd String := .keep)
    (picture : Upd (Option String) := .keep)
    (temperatureEntityId : Upd (Option String) := .keep) (now : Millis) :
    Except RegError (AreaRegistry × AreaEntry) := do
  let some old := r.data.get? areaId | throw (.keyError areaId)
  validateUpdate states old humidityEntityId temperatureEntityId
  let changed := aliases.differs old.aliases setEq || floorId.differs old.floorId (· == ·)
    || humidityEntityId.differs old.humidityEntityId (· == ·)
    || icon.differs old.icon (· == ·) || labels.differs old.labels setEq
    || picture.differs old.picture (· == ·)
    || temperatureEntityId.differs old.temperatureEntityId (· == ·)
    || name.differs old.name (· == ·)
  if !changed then return (r, old)
  let new : AreaEntry :=
    { old with
      aliases := aliases.apply old.aliases setEq
      floorId := floorId.apply old.floorId (· == ·)
      humidityEntityId := humidityEntityId.apply old.humidityEntityId (· == ·)
      icon := icon.apply old.icon (· == ·)
      labels := labels.apply old.labels setEq
      picture := picture.apply old.picture (· == ·)
      temperatureEntityId := temperatureEntityId.apply old.temperatureEntityId (· == ·)
      name := name.apply old.name (· == ·)
      modifiedAt := now }
  let r ← r.setItem areaId new
  pure (r, new)

/-- `async_reorder` -/
def reorder (r : AreaRegistry) (areaIds : List String) : Except RegError AreaRegistry := do
  let d ← reorderData r.data areaIds "The area_ids list must contain all existing area IDs exactly once"
  pure { r with data := d }

end AreaRegistry
end HALean.Registry
