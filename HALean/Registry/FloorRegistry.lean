/-
  The floor registry: `homeassistant/helpers/floor_registry.py`
  (`FloorEntry`, `FloorRegistryItems` with its alias index, `FloorRegistry`:
  lookup, create, update, delete, reorder).

  Pure model on `NNItems` (`NameRegistry.lean`). Left out: the `Store` (load,
  save, migration, `_data_to_save`), `async_schedule_save`, the
  `EVENT_FLOOR_REGISTRY_UPDATED` events, `verify_event_loop_thread`, the
  `singleton`/`hass.data` plumbing. `utcnow()` is the `now` argument.
-/
import HALean.Registry.NameRegistry

namespace HALean.Registry
open HALean (Millis)

/-- `FloorEntry` -/
structure FloorEntry extends NNBase where
  aliases : StrSet
  floorId : String
  icon : Option String := none
  level : Option Int := none

instance : NNEntry FloorEntry := ⟨FloorEntry.toNNBase⟩

/-- `FloorRegistryItems`: the base container plus `_aliases_index`
(normalized alias -> keys). -/
structure FloorItems extends NNItems FloorEntry where
  aliasesIndex : PyDict (PyDict Bool) := []

namespace FloorItems

/-- `FloorRegistryItems._index_entry` -/
def index (s : FloorItems) (key : String) (e : FloorEntry) : FloorItems :=
  let s := { s with toNNItems := s.toNNItems.indexBase key e }
  let idx := List.foldl (fun idx a => indexEntryValue key a idx) s.aliasesIndex
    (dedup (e.aliases.map normalizeName))
  { s with aliasesIndex := idx }

/-- `FloorRegistryItems._unindex_entry`: the base class first, then the
aliases of the old entry. -/
def unindex (s : FloorItems) (key : String) (repl : Option FloorEntry) :
    Except RegError FloorItems := do
  let nn ← s.toNNItems.unindexBase key repl
  let s := { s with toNNItems := nn }
  let some entry := s.data.get? key | throw (.keyError key)
  let idx ←
    if entry.aliases.isEmpty then pure s.aliasesIndex
    else (List.foldlM (fun idx a => unindexEntryValue key a idx) s.aliasesIndex
      (dedup (entry.aliases.map normalizeName)))
  pure { s with aliasesIndex := idx }

def ops : ItemOps FloorItems FloorEntry where
  data := (·.data)
  withData := fun s d => { s with data := d }
  unindex := unindex
  index := index

/-- `items[key] = entry` -/
def setItem (s : FloorItems) (key : String) (e : FloorEntry) : Except RegError FloorItems :=
  ops.setItem s key e

/-- `del items[key]` -/
def delItem (s : FloorItems) (key : String) : Except RegError FloorItems :=
  ops.delItem s key

/-- `get_floors_for_alias` -/
def getFloorsForAlias (s : FloorItems) (alias : String) : Except RegError (List FloorEntry) :=
  ((s.aliasesIndex.get? (normalizeName alias)).getD []).keys.mapM fun k =>
    match s.data.get? k with
    | some e => pure e
    | none => throw (.keyError k)

end FloorItems

abbrev FloorRegistry := FloorItems

namespace FloorRegistry

/-- `async_get_floor` -/
def getFloor (r : FloorRegistry) (floorId : String) : Option FloorEntry := r.data.get? floorId

/-- `async_get_floor_by_name` -/
def getFloorByName (r : FloorRegistry) (name : String) : Option FloorEntry :=
  r.toNNItems.getByName name

/-- `async_get_floors_by_alias` -/
def getFloorsByAlias (r : FloorRegistry) (alias : String) : Except RegError (List FloorEntry) :=
  r.getFloorsForAlias alias

/-- `async_list_floors` -/
def listFloors (r : FloorRegistry) : List FloorEntry := r.data.values

/-- `_generate_id` -/
def generateId (r : FloorRegistry) (name : String) : Except RegError String :=
  generateIdFromName r.data name

/-- `async_create` -/
def create (r : FloorRegistry) (name : String) (aliases : Option StrSet := none)
    (icon : Option String := none) (level : Option Int := none) (now : Millis) :
    Except RegError (FloorRegistry × FloorEntry) := do
  if let some floor := r.getFloorByName name then
    throw (.valueError s!"The name {name} ({floor.normalizedName}) is already in use")
  let id ← r.generateId name
  let floor : FloorEntry :=
    { aliases := aliases.getD [], icon := icon, floorId := id, name := name,
      level := level, createdAt := now, modifiedAt := now }
  let r ← r.setItem id floor
  pure (r, floor)

/-- `async_delete` -/
def delete (r : FloorRegistry) (floorId : String) : Except RegError FloorRegistry :=
  r.delItem floorId

/-- `async_update` -/
def update (r : FloorRegistry) (floorId : String) (aliases : Upd StrSet := .keep)
    (icon : Upd (Option String) := .keep) (level : Upd (Option Int) := .keep)
    (name : Upd String := .keep) (now : Millis) :
    Except RegError (FloorRegistry × FloorEntry) := do
  let some old := r.data.get? floorId | throw (.keyError floorId)
  let changed := aliases.differs old.aliases setEq || icon.differs old.icon (· == ·)
    || level.differs old.level (· == ·) || name.differs old.name (· == ·)
  if !changed then return (r, old)
  let new : FloorEntry :=
    { old with
      aliases := aliases.apply old.aliases setEq
      icon := icon.apply old.icon (· == ·)
      level := level.apply old.level (· == ·)
      name := name.apply old.name (· == ·)
      modifiedAt := now }
  let r ← r.setItem floorId new
  pure (r, new)

/-- `async_reorder` -/
def reorder (r : FloorRegistry) (floorIds : List String) : Except RegError FloorRegistry := do
  let d ← reorderData r.data floorIds "The floor_ids list must contain all existing floor IDs exactly once"
  pure { r with data := d }

end FloorRegistry
end HALean.Registry
