/-
  The category registry: `homeassistant/helpers/category_registry.py`
  (`CategoryEntry`, `CategoryRegistry`: lookup, list, create, update, delete,
  `_async_ensure_name_is_available`).

  Pure model. `categories` is `dict[scope, dict[category_id, CategoryEntry]]`
  as nested `PyDict`s. A new category's id is a fresh ULID upstream
  (`ulid_now()`); here the caller passes it (`newId`), like the clock
  (`utcnow()` is `now`). Names are unique per scope up to `str.casefold()`
  alone (spaces count, unlike the other registries' `normalize_name`).

  Left out: the `Store` (load, save, migration, `_data_to_save`),
  `async_schedule_save`, the `EVENT_CATEGORY_REGISTRY_UPDATED` events,
  `verify_event_loop_thread`, the `singleton`/`hass.data` plumbing.
-/
import CODE.HALean.Registry.NameRegistry

namespace HALean.Registry
open HALean (Millis)

/-- `CategoryEntry` -/
structure CategoryEntry where
  categoryId : String
  createdAt : Millis
  icon : Option String := none
  modifiedAt : Millis
  name : String
  deriving DecidableEq, Repr

/-- `CategoryRegistry.categories` -/
abbrev CategoryRegistry := PyDict (PyDict CategoryEntry)

namespace CategoryRegistry

/-- `async_get_category` -/
def getCategory (r : CategoryRegistry) (scope categoryId : String) : Option CategoryEntry :=
  match r.get? scope with
  | none => none
  | some cs => cs.get? categoryId

/-- `async_list_categories` -/
def listCategories (r : CategoryRegistry) (scope : String) : List CategoryEntry :=
  match r.get? scope with
  | none => []
  | some cs => cs.values

/-- `_async_ensure_name_is_available`: no category of the scope other than
`categoryId` has the same casefolded name. -/
def ensureNameIsAvailable (r : CategoryRegistry) (scope name : String)
    (categoryId : Option String := none) : Except RegError Unit :=
  match r.get? scope with
  | none => pure ()
  | some cs =>
    if cs.values.any (fun c => casefold c.name == casefold name && some c.categoryId != categoryId)
    then throw (.valueError s!"The name '{name}' is already in use")
    else pure ()

/-- `async_create` -/
def create (r : CategoryRegistry) (name scope : String) (icon : Option String := none)
    (newId : String) (now : Millis) : Except RegError (CategoryRegistry × CategoryEntry) := do
  r.ensureNameIsAvailable scope name
  let category : CategoryEntry :=
    { categoryId := newId, createdAt := now, icon := icon, modifiedAt := now, name := name }
  let r := if r.contains scope then r else r.set scope []
  let cs := (r.get? scope).getD []
  pure (r.set scope (cs.set category.categoryId category), category)

/-- `async_delete`: `del self.categories[scope][category_id]`. A scope left
empty stays in the registry. -/
def delete (r : CategoryRegistry) (scope categoryId : String) :
    Except RegError CategoryRegistry := do
  let some cs := r.get? scope | throw (.keyError scope)
  let some cs := cs.del categoryId | throw (.keyError categoryId)
  pure (r.set scope cs)

/-- `async_update`: the icon, then the name (which must be available within
the scope, ignoring this category). -/
def update (r : CategoryRegistry) (scope categoryId : String)
    (icon : Upd (Option String) := .keep) (name : Upd String := .keep) (now : Millis) :
    Except RegError (CategoryRegistry × CategoryEntry) := do
  let some cs := r.get? scope | throw (.keyError scope)
  let some old := cs.get? categoryId | throw (.keyError categoryId)
  if let .set n := name then
    if n != old.name then r.ensureNameIsAvailable scope n (some categoryId)
  if !(icon.differs old.icon (· == ·) || name.differs old.name (· == ·)) then return (r, old)
  let new : CategoryEntry :=
    { old with icon := icon.apply old.icon (· == ·), name := name.apply old.name (· == ·),
               modifiedAt := now }
  pure (r.set scope (cs.set categoryId new), new)

end CategoryRegistry
end HALean.Registry
