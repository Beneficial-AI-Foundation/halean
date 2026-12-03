/-
  The label registry: `homeassistant/helpers/label_registry.py`
  (`LabelEntry`, `LabelRegistry`: lookup, create, update, delete,
  `async_get_missing_label_ids`).

  Pure model on `NNItems` (`NameRegistry.lean`). Left out: the `Store` (load,
  save, migration, `_data_to_save`), `async_schedule_save`, the
  `EVENT_LABEL_REGISTRY_UPDATED` events, `verify_event_loop_thread`, the
  `singleton`/`hass.data` plumbing. `utcnow()` is the `now` argument.
-/
import CODE.HALean.Registry.NameRegistry

namespace HALean.Registry
open HALean (Millis)

/-- `LabelEntry` -/
structure LabelEntry extends NNBase where
  labelId : String
  description : Option String := none
  color : Option String := none
  icon : Option String := none
  deriving DecidableEq, Repr

instance : NNEntry LabelEntry := ⟨LabelEntry.toNNBase⟩

/-- `LabelRegistry.labels`: `NormalizedNameBaseRegistryItems[LabelEntry]`. -/
abbrev LabelRegistry := NNItems LabelEntry

namespace LabelRegistry

/-- `async_get_label` -/
def getLabel (r : LabelRegistry) (labelId : String) : Option LabelEntry := r.data.get? labelId

/-- `async_get_label_by_name` -/
def getLabelByName (r : LabelRegistry) (name : String) : Option LabelEntry := r.getByName name

/-- `async_list_labels` -/
def listLabels (r : LabelRegistry) : List LabelEntry := r.data.values

/-- `_generate_id` -/
def generateId (r : LabelRegistry) (name : String) : Except RegError String :=
  generateIdFromName r.data name

/-- `async_create` -/
def create (r : LabelRegistry) (name : String) (color icon description : Option String := none)
    (now : Millis) : Except RegError (LabelRegistry × LabelEntry) := do
  if let some label := r.getLabelByName name then
    throw (.valueError s!"The name {name} ({label.normalizedName}) is already in use")
  let id ← r.generateId name
  let label : LabelEntry :=
    { name := name, createdAt := now, modifiedAt := now, labelId := id,
      color := color, description := description, icon := icon }
  let r ← NNItems.setItem r id label
  pure (r, label)

/-- `async_delete` -/
def delete (r : LabelRegistry) (labelId : String) : Except RegError LabelRegistry :=
  NNItems.delItem r labelId

/-- `async_update` -/
def update (r : LabelRegistry) (labelId : String) (color : Upd (Option String) := .keep)
    (description : Upd (Option String) := .keep) (icon : Upd (Option String) := .keep)
    (name : Upd String := .keep) (now : Millis) :
    Except RegError (LabelRegistry × LabelEntry) := do
  let some old := r.data.get? labelId | throw (.keyError labelId)
  let changed := color.differs old.color (· == ·) || description.differs old.description (· == ·)
    || icon.differs old.icon (· == ·) || name.differs old.name (· == ·)
  if !changed then return (r, old)
  let new : LabelEntry :=
    { old with
      color := color.apply old.color (· == ·)
      description := description.apply old.description (· == ·)
      icon := icon.apply old.icon (· == ·)
      name := name.apply old.name (· == ·)
      modifiedAt := now }
  let r ← NNItems.setItem r labelId new
  pure (r, new)

/-- `async_get_missing_label_ids`: the ids not in the registry, as a set. -/
def missingLabelIds (r : LabelRegistry) (labelIds : List String) : StrSet :=
  dedup (labelIds.filter (fun id => (r.getLabel id).isNone))

end LabelRegistry
end HALean.Registry
