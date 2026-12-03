/-
  `helpers/registry.py::BaseRegistryItems` and
  `helpers/entity_registry.py::EntityRegistryItems`: the entity map and the
  indexes kept in step with it by `__setitem__` / `__delitem__`.

  Python dicts are insertion-ordered association lists here (`assocSet`
  overwrites in place or appends, like `d[k] = v`; deleting and adding again
  moves a key to the end). The `dict[str, Literal[True]]` buckets of the
  `defaultdict` indexes are lists of keys.

  Not translated: the `KeyError`s Python raises when an index is out of step
  with the entity map (`del self._index[...]`, `del entries[key]`,
  `self._config_entry_id_enabled_count[c]`, `data[key]`). Here those steps
  do nothing; `ItemsSpec.lean` proves they cannot happen on a registry built
  with `setItem` / `delItem` from well-formed entries, which is the only way
  `EntityRegistry` changes it.
-/
import CODE.HALean.EntityRegistry.Entry

namespace HALean.EntityRegistry

/-! ## dict helpers -/

/-- `d.get(k)` -/
def assocGet {α β : Type} [BEq α] (l : List (α × β)) (k : α) : Option β :=
  (l.find? (·.1 == k)).map (·.2)

/-- `d[k] = v`: in place if `k` is there, else at the end. -/
def assocSet {α β : Type} [BEq α] (l : List (α × β)) (k : α) (v : β) : List (α × β) :=
  match l with
  | [] => [(k, v)]
  | p :: rest => if p.1 == k then (k, v) :: rest else p :: assocSet rest k v

/-- `del d[k]` (a missing key is ignored) -/
def assocDel {α β : Type} [BEq α] (l : List (α × β)) (k : α) : List (α × β) :=
  l.filter (·.1 != k)

/-! ## the `defaultdict(dict)` indexes -/

/-- `RegistryIndexType`: value -> the keys indexed under it, in insertion
order. A bucket is never left empty (`_unindex_entry_value`). -/
abbrev Index := List (String × List String)

/-- `index.get(value, ())` -/
def Index.get (ix : Index) (v : String) : List String := (assocGet ix v).getD []

/-- `index[value][key] = True` -/
def Index.add (ix : Index) (v key : String) : Index :=
  let b := ix.get v
  assocSet ix v (if b.contains key then b else b ++ [key])

/-- `BaseRegistryItems._unindex_entry_value`: `del index[value][key]`, and
the bucket with it when that empties it. -/
def Index.del (ix : Index) (v key : String) : Index :=
  let b := (ix.get v).filter (· != key)
  if b.isEmpty then assocDel ix v else assocSet ix v b

/-- `for v in values: index[v][key] = True` -/
def Index.addAll (ix : Index) (vs : List String) (key : String) : Index :=
  vs.foldl (fun ix v => ix.add v key) ix

/-- `for v in values: _unindex_entry_value(key, v, index)` -/
def Index.delAll (ix : Index) (vs : List String) (key : String) : Index :=
  vs.foldl (fun ix v => ix.del v key) ix

/-! ## `EntityRegistryItems` -/

/-- `EntityRegistryItems`: `data` is entity_id -> entry (the `UserDict`);
the rest are the indexes its docstring lists. `entryIds` maps `entry.id` to
the entry, `index` maps `(domain, platform, unique_id)` to the entity id, and
`enabledCount` is `_config_entry_id_enabled_count`. -/
structure Items where
  data : List (String × Entry) := []
  entryIds : List (String × Entry) := []
  index : List ((String × String × String) × String) := []
  configEntryIndex : Index := []
  enabledCount : List (String × Nat) := []
  deviceIndex : Index := []
  areaIndex : Index := []
  labelsIndex : Index := []
  deriving Inhabited

/-- The values an entry is indexed under by `_index_entry`
(`if (x := entry.x) is not None`). -/
def Entry.cfgVals (e : Entry) : List String := e.configEntryId.toList
def Entry.devVals (e : Entry) : List String := e.deviceId.toList
def Entry.areaVals (e : Entry) : List String := e.areaId.toList

/-- ... and under which `_unindex_entry` removes it (`if x := entry.x`:
truthiness, so `""` is skipped). -/
def Entry.cfgValsU (e : Entry) : List String := (truthy e.configEntryId).toList
def Entry.devValsU (e : Entry) : List String := (truthy e.deviceId).toList
def Entry.areaValsU (e : Entry) : List String := (truthy e.areaId).toList

namespace Items


/-- `EntityRegistryItems._index_entry` -/
def indexEntry (it : Items) (key : String) (e : Entry) : Items :=
  { it with
    entryIds := assocSet it.entryIds e.id e
    index := assocSet it.index e.key e.entityId
    configEntryIndex := it.configEntryIndex.addAll e.cfgVals key
    enabledCount :=
      match e.configEntryId with
      | some c =>
        if e.disabledBy.isNone then assocSet it.enabledCount c ((assocGet it.enabledCount c).getD 0 + 1)
        else it.enabledCount
      | none => it.enabledCount
    deviceIndex := it.deviceIndex.addAll e.devVals key
    areaIndex := it.areaIndex.addAll e.areaVals key
    labelsIndex := it.labelsIndex.addAll e.labels key }

/-- `EntityRegistryItems._unindex_entry` (the replacement entry is unused). -/
def unindexEntry (it : Items) (key : String) : Items :=
  match assocGet it.data key with
  | none => it
  | some e =>
    { it with
      entryIds := assocDel it.entryIds e.id
      index := assocDel it.index e.key
      configEntryIndex := it.configEntryIndex.delAll e.cfgValsU key
      enabledCount :=
        match truthy e.configEntryId with
        | some c =>
          if e.disabledBy.isNone then
            let count := (assocGet it.enabledCount c).getD 0 - 1
            if count != 0 then assocSet it.enabledCount c count else assocDel it.enabledCount c
          else it.enabledCount
        | none => it.enabledCount
      deviceIndex := it.deviceIndex.delAll e.devValsU key
      areaIndex := it.areaIndex.delAll e.areaValsU key
      labelsIndex := it.labelsIndex.delAll e.labels key }

/-- `BaseRegistryItems.__setitem__`: unindex the old entry under `key`, if
any, put the new one in place (an overwritten key keeps its position), index
it. -/
def setItem (it : Items) (key : String) (e : Entry) : Items :=
  let it := if (assocGet it.data key).isSome then it.unindexEntry key else it
  ({ it with data := assocSet it.data key e }).indexEntry key e

/-- `BaseRegistryItems.__delitem__`: unindex, then delete. -/
def delItem (it : Items) (key : String) : Items :=
  let it := it.unindexEntry key
  { it with data := assocDel it.data key }

/-- `UserDict.get(key)` -/
def get? (it : Items) (key : String) : Option Entry := assocGet it.data key

/-- `key in data` -/
def contains (it : Items) (key : String) : Bool := (assocGet it.data key).isSome

/-- `values()` -/
def values (it : Items) : List Entry := it.data.map (·.2)

/-- `get_device_ids` -/
def getDeviceIds (it : Items) : List String := it.deviceIndex.map (·.1)

/-- `get_entity_id` -/
def getEntityId (it : Items) (key : String × String × String) : Option String :=
  assocGet it.index key

/-- `get_entry` -/
def getEntry (it : Items) (id : String) : Option Entry := assocGet it.entryIds id

/-- `[data[key] for key in keys]` -/
def entriesOf (it : Items) (keys : List String) : List Entry :=
  keys.filterMap fun k => assocGet it.data k

/-- `get_entries_for_device_id`. `composite` stands for
`device_registry.async_get_devices_for_composite_device_id`: the ids of the
devices a pre-migration composite device id was split into. -/
def getEntriesForDeviceId (it : Items) (composite : String → List String) (deviceId : String)
    (includeDisabledEntities : Bool := false) : List Entry :=
  let pick (keys : List String) : List Entry :=
    keys.filterMap fun k =>
      match assocGet it.data k with
      | some e => if !e.disabled || includeDisabledEntities then some e else none
      | none => none
  match it.deviceIndex.get deviceId with
  | [] => (composite deviceId).flatMap fun d => pick (it.deviceIndex.get d)
  | keys => pick keys

/-- `get_entries_for_config_entry_id` -/
def getEntriesForConfigEntryId (it : Items) (c : String) : List Entry :=
  it.entriesOf (it.configEntryIndex.get c)

/-- `get_enabled_count_for_config_entry_id` -/
def getEnabledCountForConfigEntryId (it : Items) (c : String) : Nat :=
  (assocGet it.enabledCount c).getD 0

/-- `get_entries_for_area_id` -/
def getEntriesForAreaId (it : Items) (a : String) : List Entry :=
  it.entriesOf (it.areaIndex.get a)

/-- `get_entries_for_label` -/
def getEntriesForLabel (it : Items) (l : String) : List Entry :=
  it.entriesOf (it.labelsIndex.get l)

end Items
end HALean.EntityRegistry
