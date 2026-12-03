/-
  The normalized-name registry base:
  `homeassistant/helpers/normalized_name_base_registry.py`
  (`NormalizedNameBaseRegistryEntry`, `normalize_name`,
  `NormalizedNameBaseRegistryItems`) and the generic container it extends,
  `registry.py::BaseRegistryItems.__setitem__` / `__delitem__`
  (`_unindex_entry_value` too).

  A pure model. The container is a state value: Python's insertion-ordered
  `dict`s are association lists (`PyDict`); an entry's `created_at` and
  `modified_at` are plain millisecond values that the caller supplies (upstream
  reads the clock with `utcnow()`).

  Errors are values (`RegError`): `ValueError` with Python's message,
  `KeyError` (a missing dict key), and `unsupported` for what HALean does not
  model (see `slugify?`, fuel in `generateIdFromName`).

  Shared by `AreaRegistry`, `FloorRegistry`, `LabelRegistry` (and, for
  `PyDict`/`casefold` only, `CategoryRegistry`).
-/
import CODE.HALean.Core.Types
import CODE.HALean.Automation.Slugify

namespace HALean.Registry
open HALean (Millis)

/-! ## Errors and `UNDEFINED` -/

/-- What these registries raise. -/
inductive RegError where
  /-- `ValueError(message)` -/
  | valueError (msg : String)
  /-- `KeyError(key)`: a missing dict key -/
  | keyError (key : String)
  /-- input HALean does not model -/
  | unsupported (msg : String)
  deriving DecidableEq, Repr, Inhabited

/-- `value | UNDEFINED`: `keep` is `UNDEFINED` (the keyword argument was not
passed), `set v` is `v` (which may itself be `None` when `α` is an `Option`). -/
inductive Upd (α : Type) where
  | keep
  | set (v : α)
  deriving DecidableEq, Repr

/-! ## Python dicts and sets -/

/-- A Python `dict[str, α]`, in insertion order. Keys are distinct in every
state the operations below reach. -/
abbrev PyDict (α : Type) := List (String × α)

namespace PyDict
variable {α : Type}

/-- `d.get(k)` -/
def get? : PyDict α → String → Option α
  | [], _ => none
  | (k', v) :: t, k => if k' = k then some v else get? t k

/-- `k in d` -/
def contains (d : PyDict α) (k : String) : Bool := (d.get? k).isSome

/-- `d[k] = v`: replaces in place, or appends a new key. -/
def set : PyDict α → String → α → PyDict α
  | [], k, v => [(k, v)]
  | (k', v') :: t, k, v => if k' = k then (k, v) :: t else (k', v') :: set t k v

/-- `del d[k]`: `none` is `KeyError`. -/
def del (d : PyDict α) (k : String) : Option (PyDict α) :=
  if d.contains k then some (d.filter (fun p => p.1 != k)) else none

/-- `list(d)` -/
def keys (d : PyDict α) : List String := d.map (·.1)

/-- `list(d.values())` -/
def values (d : PyDict α) : List α := d.map (·.2)

end PyDict

/-- A Python `set[str]` as a list (duplicates and order are not observable
through the operations below, which only test membership, compare as sets, or
iterate over `dedup`). -/
abbrev StrSet := List String

/-- `a == b` for two Python sets. -/
def setEq (a b : StrSet) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

/-- The elements of a set-builder `{f(x) for x in xs}`: each once. -/
def dedup : List String → List String
  | [] => []
  | x :: xs => if xs.contains x then dedup xs else x :: dedup xs

/-! ## `normalize_name` -/

/-- `str.casefold()`. Modelled by ASCII lowercasing (`Char.toLower`); Python's
casefold is full Unicode case folding (`"ß".casefold() == "ss"`), which is not
modelled, so non-ASCII names are folded differently. -/
def casefold (s : String) : String := s.map Char.toLower

/-- `str.replace(" ", "")`: removes every U+0020. -/
def removeSpaces (s : String) : String := String.ofList (s.toList.filter (· != ' '))

/-- `normalize_name`: "Normalize a name by removing whitespace and case
folding." (only U+0020 is removed). -/
def normalizeName (name : String) : String := removeSpaces (casefold name)

/-! ## The entry -/

/-- `NormalizedNameBaseRegistryEntry`: `normalized_name` is not a field but
always `normalize_name(name)` (`__post_init__`, and `dataclasses.replace`
runs it again), so it is a function of `name` here. -/
structure NNBase where
  name : String
  createdAt : Millis
  modifiedAt : Millis
  deriving DecidableEq, Repr, Inhabited

/-- `entry.normalized_name` -/
def NNBase.normalizedName (b : NNBase) : String := normalizeName b.name

/-- Entries that carry a `NormalizedNameBaseRegistryEntry`. -/
class NNEntry (E : Type) where
  toNN : E → NNBase

namespace NNEntry
variable {E : Type} [NNEntry E]
def name (e : E) : String := (toNN e).name
def normalizedName (e : E) : String := (toNN e).normalizedName
end NNEntry

/-! ## The container -/

/-- `NormalizedNameBaseRegistryItems`: `data` (key -> entry) and the
`_normalized_names` index (normalized name -> entry). -/
structure NNItems (E : Type) where
  data : PyDict E := []
  names : PyDict E := []

/-- How a container's `__setitem__` / `__delitem__` reach its own indices:
`BaseRegistryItems` is generic over `_index_entry` and `_unindex_entry`. -/
structure ItemOps (S E : Type) where
  data : S → PyDict E
  withData : S → PyDict E → S
  unindex : S → String → Option E → Except RegError S
  index : S → String → E → S

/-- `BaseRegistryItems.__setitem__` -/
def ItemOps.setItem {S E : Type} (o : ItemOps S E) (s : S) (key : String) (entry : E) :
    Except RegError S := do
  let s ← if (o.data s).contains key then o.unindex s key (some entry) else pure s
  let s := o.withData s ((o.data s).set key entry)
  pure (o.index s key entry)

/-- `BaseRegistryItems.__delitem__` -/
def ItemOps.delItem {S E : Type} (o : ItemOps S E) (s : S) (key : String) :
    Except RegError S := do
  let s ← o.unindex s key none
  match (o.data s).del key with
  | some d => pure (o.withData s d)
  | none => throw (.keyError key)

/-- `BaseRegistryItems._unindex_entry_value` on a
`defaultdict(dict)` index: a missing `index[value]` or `entries[key]` is a
`KeyError(key)`; a value left with no entries is dropped. -/
def unindexEntryValue (key value : String) (index : PyDict (PyDict Bool)) :
    Except RegError (PyDict (PyDict Bool)) :=
  match index.get? value with
  | none => throw (.keyError key)
  | some entries =>
    match entries.del key with
    | none => throw (.keyError key)
    | some entries' =>
      if entries'.isEmpty then
        match index.del value with
        | some i => pure i
        | none => throw (.keyError value)
      else pure (index.set value entries')

/-- `index[value][key] = True` on a `defaultdict(dict)`. -/
def indexEntryValue (key value : String) (index : PyDict (PyDict Bool)) :
    PyDict (PyDict Bool) :=
  index.set value (((index.get? value).getD []).set key true)

namespace NNItems
variable {E : Type} [NNEntry E]

/-- `NormalizedNameBaseRegistryItems._unindex_entry`: the old entry's name is
checked against the replacement's, then dropped from the name index. -/
def unindexBase (it : NNItems E) (key : String) (repl : Option E) :
    Except RegError (NNItems E) := do
  let some old := it.data.get? key | throw (.keyError key)
  if let some r := repl then
    let n := NNEntry.normalizedName r
    if n != NNEntry.normalizedName old && (it.names.get? n).isSome then
      throw (.valueError s!"The name {NNEntry.name r} ({n}) is already in use")
  let some names := it.names.del (NNEntry.normalizedName old) | throw (.keyError (NNEntry.normalizedName old))
  pure { it with names := names }

/-- `NormalizedNameBaseRegistryItems._index_entry` -/
def indexBase (it : NNItems E) (_key : String) (e : E) : NNItems E :=
  { it with names := it.names.set (NNEntry.normalizedName e) e }

def ops : ItemOps (NNItems E) E where
  data := (·.data)
  withData := fun s d => { s with data := d }
  unindex := unindexBase
  index := indexBase

/-- `items[key] = entry` -/
def setItem (it : NNItems E) (key : String) (entry : E) : Except RegError (NNItems E) :=
  ops.setItem it key entry

/-- `del items[key]` -/
def delItem (it : NNItems E) (key : String) : Except RegError (NNItems E) :=
  ops.delItem it key

/-- `get_by_name` -/
def getByName (it : NNItems E) (name : String) : Option E :=
  it.names.get? (normalizeName name)

/-- `key in items` -/
def mem (it : NNItems E) (key : String) : Bool := it.data.contains key

end NNItems

/-- `generate_id_from_name`'s loop: `while suggestion in self: tries += 1;
suggestion = f"{base}_{tries}"`. Upstream loops until a name is free; the
number of candidates tried is bounded by the number of keys plus one in
practice, so `fuel` (given as that) only makes Lean see termination. `none`:
out of fuel. -/
def genLoop {E : Type} (data : PyDict E) (base : String) :
    String → Nat → Nat → Option String
  | _, _, 0 => none
  | suggestion, tries, fuel + 1 =>
    if data.contains suggestion then
      genLoop data base (base ++ "_" ++ toString (tries + 1)) (tries + 1) fuel
    else some suggestion

/-- `generate_id_from_name(name)` over a dict of the existing keys.
`slugify` (`util.slugify`) is `HALean.Automation.slugify?`, which does not
model non-ASCII text; there the result is `unsupported`. -/
def generateIdFromName {E : Type} (data : PyDict E) (name : String) : Except RegError String :=
  match HALean.Automation.slugify? name with
  | none => throw (.unsupported "util.slugify of this text (non-ASCII or HTML entities) is not modelled")
  | some base =>
    match genLoop data base base 1 (data.length + 1) with
    | some s => pure s
    | none => throw (.unsupported "generate_id_from_name: out of fuel")

/-- `[data[key] for key in keys]`: `data[key]` is a `KeyError` for a key that is
not stored. -/
def entriesOfKeys {E : Type} (data : PyDict E) (ks : List String) : Except RegError (List E) :=
  ks.mapM fun k =>
    match data.get? k with
    | some e => pure e
    | none => throw (.keyError k)

/-- `UNDEFINED` handling shared by the `async_update` methods: the new value
of a field (`value if value is not UNDEFINED and value != old`, else `old`).
`eq` is Python's `==` for the field's type. -/
def Upd.apply {α : Type} (u : Upd α) (old : α) (eq : α → α → Bool) : α :=
  match u with
  | .keep => old
  | .set v => if eq v old then old else v

/-- `value is not UNDEFINED and value != old`: the field is in `new_values`. -/
def Upd.differs {α : Type} (u : Upd α) (old : α) (eq : α → α → Bool) : Bool :=
  match u with
  | .keep => false
  | .set v => !eq v old

/-- `async_reorder`'s check and rebuild: `set(ids) != set(existing keys)` is a
`ValueError(msg)`, otherwise `{id: data[id] for id in ids}` (a duplicated id
keeps its first position). -/
def reorderData {E : Type} (data : PyDict E) (ids : List String) (msg : String) :
    Except RegError (PyDict E) :=
  if setEq ids data.keys then
    ids.foldlM (fun d id =>
      match data.get? id with
      | some v => pure (d.set id v)
      | none => throw (.keyError id)) []
  else throw (.valueError msg)

end HALean.Registry
