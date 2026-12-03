/-
  `helpers/entity_registry.py`: the `RegistryEntry` value and what is derived
  from it, plus the small enums and error type the rest of the registry uses.

  What is modelled and what is not (the whole `HALean/EntityRegistry/` model):

  * Modelled: every `RegistryEntry` field except the two timestamps
    (`created_at`, `modified_at`), `compat_aliases` and the internal `_cache`.
    `id` is the entry's uuid; upstream draws it at random, so callers pass it.
  * `UNDEFINED` (`helpers/typing.py`) is `Upd.undefined`: an argument that was
    not given, as opposed to `None`.
  * Python values that are enum members or `str` subclasses by type
    (`RegistryEntryDisabler`, `RegistryEntryHider`, `EntityCategory`) are
    modelled by their type, so the `isinstance` checks of `_validate_item`
    cannot fail and are not translated.
  * Python sets (`labels`) are lists without duplicates; their equality
    (`!=` in `_async_update_entity`) is set equality (`setEq`).
-/
import CODE.HALean.Core.State
import CODE.HALean.Automation.Slugify
import CODE.HALean.Template.PyInt

open Lean HALean.Core

namespace HALean.EntityRegistry

/-- `homeassistant.const.MAX_LENGTH_STATE_DOMAIN` -/
def MAX_LENGTH_STATE_DOMAIN : Nat := 64

/-- `homeassistant.const.MAX_LENGTH_STATE_ENTITY_ID` -/
def MAX_LENGTH_STATE_ENTITY_ID : Nat := 255

/-- `helpers/typing.py::UNDEFINED`: `undefined` is the `UNDEFINED` singleton
("argument not given"); `val v` is any other value, including `None` when
`α` is an `Option`. -/
inductive Upd (α : Type) where
  | undefined
  | val (a : α)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- `x is not UNDEFINED and x != old`: the new value, when it is given and
differs from `old`. -/
def Upd.changed {α : Type} [BEq α] : Upd α → α → Option α
  | .undefined, _ => none
  | .val v, old => if v != old then some v else none

def Upd.isUndefined {α : Type} : Upd α → Bool
  | .undefined => true
  | .val _ => false

/-- `none_if_undefined` (inside `async_get_or_create`). -/
def Upd.noneIfUndefined {α : Type} : Upd (Option α) → Option α
  | .undefined => none
  | .val v => v

/-- Python truthiness of `str | UNDEFINED | None`: given and non-empty. -/
def Upd.truthy : Upd (Option String) → Option String
  | .val (some s) => if s ≠ "" then some s else none
  | _ => none

/-- `if x:` on an optional string. -/
def truthy (o : Option String) : Option String := o.filter (· ≠ "")

/-- `RegistryEntryDisabler` -/
inductive Disabler where
  | configEntry | device | hass | integration | user
  deriving Repr, BEq, DecidableEq, Inhabited

/-- `RegistryEntryHider` -/
inductive Hider where
  | integration | user
  deriving Repr, BEq, DecidableEq, Inhabited

/-- `registry.py::NextNamePart` -/
inductive NextNamePart where
  | area | device | parentDevice
  deriving Repr, BEq, DecidableEq, Inhabited

/-- `EntityNamePart` -/
inductive EntityNamePart where
  | area | device | entity | floor | parentDevice
  deriving Repr, BEq, DecidableEq, Inhabited

/-- `AliasEntry = str | ComputedNameType` (`COMPUTED_NAME`) -/
inductive Alias where
  | computed
  | str (s : String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The Python exceptions the registry raises, by class, with the data of the
message (`ValueError` carries its exact message). `unsupported`: input outside
what the model covers (non-ASCII text where Python uses `casefold`/`lower`, or
a name `slugify?` does not model); it is a rejection, not a guess. -/
inductive RegErr where
  /-- `MaxLengthExceeded(value, property_name, max_length)` -/
  | maxLengthExceeded (value property : String) (max : Nat)
  /-- `ValueError(msg)` -/
  | valueError (msg : String)
  /-- `probatio.Invalid(msg)` -/
  | invalid (msg : String)
  /-- `AttributeError`: `None.disabled_by` on a config entry that is gone -/
  | attributeError
  /-- `KeyError`: `self.entities[entity_id]` on an id that is not registered -/
  | keyError (key : String)
  | unsupported (msg : String)
  deriving Repr, BEq, DecidableEq, Inhabited

abbrev M := Except RegErr

/-- Python's `==` between two `dict`s, as association lists. -/
def dictEq {β : Type} [BEq β] (a b : List (String × β)) : Bool :=
  a.length == b.length && a.all fun p => b.any fun q => q.1 == p.1 && q.2 == p.2

/-- Python's `==` between two `set`s, as lists without duplicates. -/
def setEq (a b : List String) : Bool :=
  a.all (b.contains ·) && b.all (a.contains ·)

/-- `RegistryEntry`. -/
structure Entry where
  entityId : String
  uniqueId : String
  platform : String
  previousUniqueId : Option String := none
  aliases : List Alias := []
  areaId : Option String := none
  categories : List (String × String) := []
  /-- `Mapping[str, Any] | None`, a JSON object -/
  capabilities : Option Json := none
  configEntryId : Option String := none
  configSubentryId : Option String := none
  deviceClass : Option String := none
  deviceId : Option String := none
  disabledBy : Option Disabler := none
  /-- `EntityCategory` (a `StrEnum`), by its value -/
  entityCategory : Option String := none
  hasEntityName : Bool := false
  hiddenBy : Option Hider := none
  icon : Option String := none
  id : String
  labels : List String := []
  name : Option String := none
  objectIdBase : Option String := none
  /-- `options`: domain -> options mapping -/
  options : List (String × Json) := []
  originalDeviceClass : Option String := none
  originalIcon : Option String := none
  originalName : Option String := none
  suggestedObjectId : Option String := none
  supportedFeatures : Nat := 0
  translationKey : Option String := none
  unitOfMeasurement : Option String := none
  /-- `eq=False` upstream, but it is part of the value here -/
  originalNameUnprefixed : Option String := none
  deriving Repr, BEq, Inhabited

/-- The `domain` attribute: `split_entity_id(entity_id)[0]`, computed again
whenever `attr.evolve` builds a new entry (it is `init=False`). The registry
only holds valid ids, for which `splitEntityId` succeeds. -/
def Entry.domain (e : Entry) : String := ((splitEntityId e.entityId).map (·.1)).getD ""

/-- `RegistryEntry.disabled` -/
def Entry.disabled (e : Entry) : Bool := e.disabledBy.isSome

/-- `RegistryEntry.hidden` -/
def Entry.hidden (e : Entry) : Bool := e.hiddenBy.isSome

/-- `_entity_next_name_part` -/
def entityNextNamePart (areaId deviceId : Option String) : Option NextNamePart :=
  if areaId.isSome then some .area
  else if deviceId.isSome then some .device
  else none

/-- `RegistryEntry.next_name_part` -/
def Entry.nextNamePart (e : Entry) : Option NextNamePart :=
  entityNextNamePart e.areaId e.deviceId

/-- The `(domain, platform, unique_id)` key of the unique-id index. -/
def Entry.key (e : Entry) : String × String × String := (e.domain, e.platform, e.uniqueId)

/-- What the indexes need of an entry: no empty-string link ids (the indexes
add them under `is not None` but remove them under truthiness, see
`Items.unindexEntry`) and no repeated labels (a set upstream). -/
def Entry.WF (e : Entry) : Prop :=
  e.configEntryId ≠ some "" ∧ e.deviceId ≠ some "" ∧ e.areaId ≠ some "" ∧ e.labels.Nodup

end HALean.EntityRegistry
