/-
  What `AreaRegistry`'s public methods do (`area_registry.py`), on top of the
  container theorems in `AreaRegistrySpec.lean`.

  * `validate_*`: `_validate_temperature_entity` / `_validate_humidity_entity`
    raise `ValueError` for an unknown entity ("does not exist") and for one
    that is not a `sensor` of the right device class ("is not a ... sensor").
  * `create_duplicate_name`, `create_bad_humidity`, `create_bad_temperature`:
    the checks of `async_create` run in order: a taken name (up to
    `normalize_name`), then the humidity entity, then the temperature entity.
  * `create_spec`, `create_lookups`: otherwise the area is stored under an
    unused id and found by id, by name, by each label, alias and its floor.
  * `delete_spec`, `delete_missing`: `async_delete` (the part that is
    modelled) removes the area from the data and all four indices; a missing
    id is a `KeyError`.
  * `update_missing`, `update_nothing_changes`, `update_same_values`,
    `update_inv`: `async_update` of a missing id raises `KeyError`; with
    nothing (or nothing new) to change it returns the old entry; a successful
    update keeps the container consistent.
  * `getOrCreate_existing`: `async_get_or_create` of an existing name returns
    the area and changes nothing.
  * `reorder_error`, `reorder_spec`: as for floors.
  * `floor_empty_string_stale_index`: the upstream quirk with floor id `""`.
-/
import PROOF.HALeanProofs.Registry.AreaRegistrySpec

namespace HALean.Registry
open NNItems

theorem setEq_refl' (a : StrSet) : setEq a a = true := by
  simp [setEq]

/-! ## The sensor validations -/

theorem validate_unknown (kind : String) (states : States) (entityId : String)
    (h : states entityId = none) :
    validateSensorEntity kind states entityId =
      .error (.valueError s!"Entity {entityId} does not exist") := by
  simp [validateSensorEntity, h]
  rfl

theorem validate_wrong_kind (kind : String) (states : States) (entityId : String) (st : EntityInfo)
    (h : states entityId = some st) (hw : st.domain ≠ "sensor" ∨ st.deviceClass ≠ some kind) :
    validateSensorEntity kind states entityId =
      .error (.valueError s!"Entity {entityId} is not a {kind} sensor") := by
  have : (st.domain != "sensor" || st.deviceClass != some kind) = true := by
    rcases hw with hw | hw <;> simp [hw]
  simp [validateSensorEntity, h, this]
  rfl

theorem validate_ok (kind : String) (states : States) (entityId : String) (st : EntityInfo)
    (h : states entityId = some st) (hd : st.domain = "sensor") (hc : st.deviceClass = some kind) :
    validateSensorEntity kind states entityId = .ok () := by
  simp [validateSensorEntity, h, hd, hc]
  rfl

namespace AreaItems

/-- `get_areas_for_label(label)` on a consistent container gives exactly the
stored areas that have the label. -/
theorem getAreasForLabel_spec (s : AreaItems) (h : Inv s) (label : String) :
    ∃ L, s.getAreasForLabel label = .ok L ∧
      ∀ x, x ∈ L ↔ (∃ k, s.data.get? k = some x) ∧ label ∈ labelProj x := by
  obtain ⟨L, hL, hx⟩ := entriesOfIndex_ok s.data s.labelsIndex label (by
    intro k hk
    obtain ⟨e, he, _⟩ := (h.labels _ k).1 hk
    exact ⟨e, he⟩)
  refine ⟨L, hL, ?_⟩
  intro x
  rw [hx]
  constructor
  · rintro ⟨k, hk, hx'⟩
    obtain ⟨e, he, hm⟩ := (h.labels _ k).1 hk
    rw [hx'] at he; cases he
    exact ⟨⟨k, hx'⟩, hm⟩
  · rintro ⟨⟨k, hk⟩, hm⟩
    exact ⟨k, (h.labels _ k).2 ⟨x, hk, hm⟩, hk⟩

/-- `get_areas_for_floor(floor)` gives exactly the stored areas on the floor. -/
theorem getAreasForFloor_spec (s : AreaItems) (h : Inv s) (floor : String) :
    ∃ L, s.getAreasForFloor floor = .ok L ∧
      ∀ x, x ∈ L ↔ (∃ k, s.data.get? k = some x) ∧ x.floorId = some floor := by
  obtain ⟨L, hL, hx⟩ := entriesOfIndex_ok s.data s.floorsIndex floor (by
    intro k hk
    obtain ⟨e, he, _⟩ := (h.floors _ k).1 hk
    exact ⟨e, he⟩)
  refine ⟨L, hL, ?_⟩
  intro x
  rw [hx]
  constructor
  · rintro ⟨k, hk, hx'⟩
    obtain ⟨e, he, hm⟩ := (h.floors _ k).1 hk
    rw [hx'] at he; cases he
    exact ⟨⟨k, hx'⟩, by simpa [floorProj] using hm⟩
  · rintro ⟨⟨k, hk⟩, hm⟩
    exact ⟨k, (h.floors _ k).2 ⟨x, hk, by simp [floorProj, hm]⟩, hk⟩

/-- `get_areas_for_alias(alias)` gives exactly the stored areas one of whose aliases
normalizes like `alias`. -/
theorem getAreasForAlias_spec (s : AreaItems) (h : Inv s) (alias : String) :
    ∃ L, s.getAreasForAlias alias = .ok L ∧
      ∀ x, x ∈ L ↔ (∃ k, s.data.get? k = some x) ∧ normalizeName alias ∈ aliasProj x := by
  obtain ⟨L, hL, hx⟩ := entriesOfIndex_ok s.data s.aliasesIndex (normalizeName alias) (by
    intro k hk
    obtain ⟨e, he, _⟩ := (h.aliases _ k).1 hk
    exact ⟨e, he⟩)
  refine ⟨L, hL, ?_⟩
  intro x
  rw [hx]
  constructor
  · rintro ⟨k, hk, hx'⟩
    obtain ⟨e, he, hm⟩ := (h.aliases _ k).1 hk
    rw [hx'] at he; cases he
    exact ⟨⟨k, hx'⟩, hm⟩
  · rintro ⟨⟨k, hk⟩, hm⟩
    exact ⟨k, (h.aliases _ k).2 ⟨x, hk, hm⟩, hk⟩

end AreaItems

namespace AreaRegistry
open AreaItems

/-- A taken name (up to `normalize_name`) is refused first, before any entity is
validated. -/
theorem create_duplicate_name (r : AreaRegistry) (states : States) (name : String) (a : AreaEntry)
    (aliases : Option StrSet) (floorId humidityEntityId icon : Option String)
    (labels : Option StrSet) (picture temperatureEntityId : Option String) (now : HALean.Millis)
    (h : r.getAreaByName name = some a) :
    r.create states name aliases floorId humidityEntityId icon labels picture temperatureEntityId now =
      .error (.valueError s!"The name {name} ({a.normalizedName}) is already in use") := by
  unfold create
  simp [h]
  rfl

/-- A humidity entity that fails validation is refused (after the name check,
before the temperature entity is looked at). -/
theorem create_bad_humidity (r : AreaRegistry) (states : States) (name : String)
    (aliases : Option StrSet) (floorId : Option String) (e : String) (icon : Option String)
    (labels : Option StrSet) (picture temperatureEntityId : Option String) (now : HALean.Millis)
    (m : RegError) (hn : r.getAreaByName name = none)
    (hv : validateHumidityEntity states e = .error m) :
    r.create states name aliases floorId (some e) icon labels picture temperatureEntityId now =
      .error m := by
  unfold create
  simp only [hn]
  simp [hv]
  rfl

/-- A temperature entity that fails validation is refused (the humidity entity,
if any, was valid). -/
theorem create_bad_temperature (r : AreaRegistry) (states : States) (name : String)
    (aliases : Option StrSet) (floorId humidityEntityId : Option String) (e : String)
    (icon : Option String) (labels : Option StrSet) (picture : Option String)
    (now : HALean.Millis) (m : RegError) (hn : r.getAreaByName name = none)
    (hh : ∀ x, humidityEntityId = some x → validateHumidityEntity states x = .ok ())
    (hv : validateTemperatureEntity states e = .error m) :
    r.create states name aliases floorId humidityEntityId icon labels picture (some e) now =
      .error m := by
  unfold create
  simp only [hn]
  cases humidityEntityId with
  | none => simp [hv]; rfl
  | some x => simp [hh x rfl, hv]; rfl

set_option maxHeartbeats 1600000 in
/-- A successful `async_create` (the name is free, the entities validate, the id
is generated, the floor id is not `""`): the area has the given fields and the
clock's time for both stamps, its id was unused, afterwards it is found by id
and by name, the registry is consistent and other areas are unchanged. -/
theorem create_spec (r : AreaRegistry) (h : Inv r) (states : States) (name : String)
    (aliases : Option StrSet) (floorId humidityEntityId icon : Option String)
    (labels : Option StrSet) (picture temperatureEntityId : Option String) (now : HALean.Millis)
    (id : String) (hfloor : floorId ≠ some "")
    (hn : r.getAreaByName name = none)
    (hH : ∀ x, humidityEntityId = some x → validateHumidityEntity states x = .ok ())
    (hT : ∀ x, temperatureEntityId = some x → validateTemperatureEntity states x = .ok ())
    (hg : r.generateId name = .ok id) :
    ∃ r' a, r.create states name aliases floorId humidityEntityId icon labels picture
        temperatureEntityId now = .ok (r', a) ∧
      Inv r' ∧ a.id = id ∧ a.name = name ∧ a.aliases = aliases.getD [] ∧ a.labels = labels.getD [] ∧
      a.floorId = floorId ∧ a.humidityEntityId = humidityEntityId ∧
      a.temperatureEntityId = temperatureEntityId ∧ a.icon = icon ∧ a.picture = picture ∧
      a.createdAt = now ∧ a.modifiedAt = now ∧
      r.getArea id = none ∧ r'.getArea id = some a ∧ r'.getAreaByName name = some a ∧
      ∀ k, k ≠ id → r'.getArea k = r.getArea k := by
  have hid := (generateIdFromName_sound r.data name id hg).1
  have hk : r.data.get? id = none := by
    cases hh : r.data.get? id
    · rfl
    · simp [PyDict.contains, hh] at hid
  obtain ⟨s', hs, hinv, hdat, hnm⟩ := AreaItems.setItem_new_key r h id
    { aliases := aliases.getD [], floorId := floorId, humidityEntityId := humidityEntityId,
      icon := icon, id := id, labels := labels.getD [], name := name, picture := picture,
      temperatureEntityId := temperatureEntityId, createdAt := now, modifiedAt := now }
    hk hn hfloor
  have hcreate : r.create states name aliases floorId humidityEntityId icon labels picture
      temperatureEntityId now = .ok (s',
        { aliases := aliases.getD [], floorId := floorId, humidityEntityId := humidityEntityId,
          icon := icon, id := id, labels := labels.getD [], name := name, picture := picture,
          temperatureEntityId := temperatureEntityId, createdAt := now, modifiedAt := now }) := by
    unfold create
    simp only [hn]
    cases hx : humidityEntityId with
    | none =>
      cases hy : temperatureEntityId with
      | none => simp only [hx, hy] at hs; simp [hg, hs, bind, Except.bind, Functor.map, Except.map]; rfl
      | some y => simp only [hx, hy] at hs; simp [hT y hy, hg, hs, bind, Except.bind, Functor.map, Except.map]; rfl
    | some x =>
      cases hy : temperatureEntityId with
      | none => simp only [hx, hy] at hs; simp [hH x hx, hg, hs, bind, Except.bind, Functor.map, Except.map]; rfl
      | some y => simp only [hx, hy] at hs; simp [hH x hx, hT y hy, hg, hs, bind, Except.bind, Functor.map, Except.map]; rfl
  refine ⟨s', _, hcreate, hinv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hk, ?_, ?_, ?_⟩
  · simp [getArea, hdat, PyDict.get?_set]
  · show s'.names.get? (normalizeName name) = _
    rw [hnm, PyDict.get?_set]
    simp [NNEntry.normalizedName, NNBase.normalizedName, NNEntry.toNN]
  · intro k hkk; simp [getArea, hdat, PyDict.get?_set, hkk]

/-- After a successful `async_create`, the new area is found by each of its
labels, by each of its aliases (in any spelling with the same normalized name)
and on its floor. -/
theorem create_lookups (r' : AreaRegistry) (hr' : Inv r') (a : AreaEntry)
    (hget : r'.getArea a.id = some a) :
    (∀ l ∈ a.labels, ∃ L, r'.entriesForLabel l = .ok L ∧ a ∈ L) ∧
    (∀ al ∈ a.aliases, ∃ L, r'.getAreasByAlias al = .ok L ∧ a ∈ L) ∧
    (∀ f, a.floorId = some f → ∃ L, r'.entriesForFloor f = .ok L ∧ a ∈ L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨L, hL, hx⟩ := getAreasForLabel_spec r' hr' l
    exact ⟨L, hL, (hx a).2 ⟨⟨_, hget⟩, hl⟩⟩
  · intro al hal
    obtain ⟨L, hL, hx⟩ := getAreasForAlias_spec r' hr' al
    exact ⟨L, hL, (hx a).2 ⟨⟨_, hget⟩, List.mem_map_of_mem hal⟩⟩
  · intro f hf
    obtain ⟨L, hL, hx⟩ := getAreasForFloor_spec r' hr' f
    exact ⟨L, hL, (hx a).2 ⟨⟨_, hget⟩, hf⟩⟩

/-- `async_get_or_create` of a name that exists returns that area and changes
nothing. -/
theorem getOrCreate_existing (r : AreaRegistry) (states : States) (name : String) (a : AreaEntry)
    (now : HALean.Millis) (h : r.getAreaByName name = some a) :
    r.getOrCreate states name now = .ok (r, a) := by
  unfold getOrCreate
  simp [h]
  rfl

/-- `async_delete` (without the device and entity registry clean-up) of a stored
area. -/
theorem delete_spec (r : AreaRegistry) (h : Inv r) (areaId : String) (a : AreaEntry)
    (hk : r.getArea areaId = some a) :
    ∃ r', r.delete areaId = .ok r' ∧ Inv r' ∧ r'.getArea areaId = none ∧
      r'.names.get? (NNEntry.normalizedName a) = none ∧
      (∀ v, ¬ idxMem r'.labelsIndex v areaId) ∧ (∀ v, ¬ idxMem r'.aliasesIndex v areaId) ∧
      (∀ v, ¬ idxMem r'.floorsIndex v areaId) ∧
      ∀ k, k ≠ areaId → r'.getArea k = r.getArea k := by
  obtain ⟨r', h1, h2, h3, h4, h5, h6, h7, h8⟩ := AreaItems.delItem_spec r h areaId a hk
  exact ⟨r', h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- `async_delete` of an unknown id raises `KeyError`. -/
theorem delete_missing (r : AreaRegistry) (areaId : String) (hk : r.getArea areaId = none) :
    r.delete areaId = .error (.keyError areaId) := by
  show AreaItems.ops.delItem r areaId = _
  simp only [ItemOps.delItem, AreaItems.ops]
  unfold AreaItems.unindex
  have : r.toNNItems.unindexBase areaId none = .error (.keyError areaId) := by
    simp [NNItems.unindexBase, getArea] at *
    simp [hk]
    rfl
  rw [this]
  rfl

/-- `async_update` of an unknown id raises `KeyError`. -/
theorem update_missing (r : AreaRegistry) (states : States) (areaId : String)
    (aliases : Upd StrSet) (floorId humidityEntityId icon : Upd (Option String))
    (labels : Upd StrSet) (name : Upd String) (picture temperatureEntityId : Upd (Option String))
    (now : HALean.Millis) (hk : r.getArea areaId = none) :
    r.update states areaId aliases floorId humidityEntityId icon labels name picture
      temperatureEntityId now = .error (.keyError areaId) := by
  unfold update
  simp [getArea] at hk
  simp [hk]
  rfl

/-- With the entities the area already has nothing is validated. -/
theorem validateUpdate_same (states : States) (old : AreaEntry) :
    validateUpdate states old (.set old.humidityEntityId) (.set old.temperatureEntityId) = .ok () := by
  simp [validateUpdate, Upd.differs]
  rfl

/-- `async_update(area_id)` with nothing to change returns the entry as it is. -/
theorem update_nothing_changes (r : AreaRegistry) (states : States) (areaId : String)
    (old : AreaEntry) (now : HALean.Millis) (hk : r.getArea areaId = some old) :
    r.update states areaId .keep .keep .keep .keep .keep .keep .keep .keep now = .ok (r, old) := by
  unfold update
  simp [getArea] at hk
  simp [hk, Upd.differs]
  rfl

/-- `async_update` with the values the area already has changes nothing, and
validates nothing (aliases and labels are compared as sets). -/
theorem update_same_values (r : AreaRegistry) (states : States) (areaId : String)
    (old : AreaEntry) (now : HALean.Millis) (hk : r.getArea areaId = some old) :
    r.update states areaId (.set old.aliases) (.set old.floorId) (.set old.humidityEntityId)
      (.set old.icon) (.set old.labels) (.set old.name) (.set old.picture)
      (.set old.temperatureEntityId) now = .ok (r, old) := by
  unfold update
  simp [getArea] at hk
  simp [hk, Upd.differs, setEq_refl', validateUpdate_same]
  rfl

/-- A successful update (that does not move the area to floor `""`) keeps the
registry consistent. -/
theorem update_inv (r r' : AreaRegistry) (h : Inv r) (states : States) (areaId : String)
    (aliases : Upd StrSet) (floorId humidityEntityId icon : Upd (Option String))
    (labels : Upd StrSet) (name : Upd String) (picture temperatureEntityId : Upd (Option String))
    (now : HALean.Millis) (e : AreaEntry) (hfloor : floorId ≠ .set (some ""))
    (hok : r.update states areaId aliases floorId humidityEntityId icon labels name picture
      temperatureEntityId now = .ok (r', e)) : Inv r' := by
  unfold update at hok
  cases hk : r.data.get? areaId with
  | none => simp only [hk] at hok; cases hok
  | some old =>
    simp only [hk] at hok
    cases hv : validateUpdate states old humidityEntityId temperatureEntityId with
    | error m => simp only [hv] at hok; cases hok
    | ok _ =>
      simp only [hv] at hok
      simp only [bind, Except.bind] at hok
      split at hok
      · cases hok; exact h
      · obtain ⟨r2, hset, hb⟩ := exceptMap_eq_ok _ _ _ hok
        have : r2 = r' := by simpa using congrArg Prod.fst hb
        subst this
        have he : (floorId.apply old.floorId (· == ·)) ≠ some "" := by
          cases floorId with
          | keep => exact h.noEmptyFloor areaId old hk
          | set v =>
            by_cases hv : (v == old.floorId) = true
            · simp [Upd.apply, hv]; exact h.noEmptyFloor areaId old hk
            · simp only [Upd.apply, hv]
              simpa using fun e => hfloor (by rw [e])
        exact AreaItems.setItem_inv_existing r r2 h areaId _ old hk he hset

/-- `async_update` with a new humidity entity that fails validation is refused,
whatever else is being changed. -/
theorem update_bad_humidity (r : AreaRegistry) (states : States) (areaId : String)
    (aliases : Upd StrSet) (floorId : Upd (Option String)) (e : String) (icon : Upd (Option String))
    (labels : Upd StrSet) (name : Upd String) (picture temperatureEntityId : Upd (Option String))
    (now : HALean.Millis) (old : AreaEntry) (m : RegError) (hk : r.getArea areaId = some old)
    (hd : some e ≠ old.humidityEntityId) (hv : validateHumidityEntity states e = .error m) :
    r.update states areaId aliases floorId (.set (some e)) icon labels name picture
      temperatureEntityId now = .error m := by
  unfold update
  simp only [getArea] at hk
  simp only [hk]
  have : validateUpdate states old (.set (some e)) temperatureEntityId = .error m := by
    simp [validateUpdate, Upd.differs, hd, hv]
    rfl
  rw [this]
  rfl

/-- `async_reorder` with ids that are not exactly the existing ids raises
`ValueError`. -/
theorem reorder_error (r : AreaRegistry) (areaIds : List String)
    (h : setEq areaIds r.data.keys = false) :
    r.reorder areaIds = .error (.valueError
      "The area_ids list must contain all existing area IDs exactly once") := by
  unfold reorder
  rw [reorderData_error _ _ _ h]
  rfl

/-- `async_reorder` with exactly the existing ids: every lookup and index is
unchanged, and for distinct ids the registry lists the areas in the given order. -/
theorem reorder_spec (r : AreaRegistry) (areaIds : List String)
    (h : setEq areaIds r.data.keys = true) :
    ∃ r', r.reorder areaIds = .ok r' ∧ (∀ k, r'.getArea k = r.getArea k) ∧
      (areaIds.Nodup → r'.data.keys = areaIds) ∧ r'.names = r.names ∧
      r'.labelsIndex = r.labelsIndex ∧ r'.floorsIndex = r.floorsIndex ∧
      r'.aliasesIndex = r.aliasesIndex := by
  obtain ⟨d', h1, h2, h3⟩ := reorderData_spec r.data areaIds
    "The area_ids list must contain all existing area IDs exactly once" h
  refine ⟨{ r with data := d' }, ?_, h2, h3, rfl, rfl, rfl, rfl⟩
  unfold reorder
  rw [h1]
  rfl

end AreaRegistry

/-- An upstream quirk, kept: `_index_entry` indexes a floor id when it `is not
None`, `_unindex_entry` drops it only when it is truthy. An area created with
floor id `""` and then deleted stays in `_floors_index[""]`, and
`get_areas_for_floor("")` then raises `KeyError` (the index lists a key the
data no longer has). -/
theorem floor_empty_string_stale_index :
    (match (do
      let s ← AreaItems.setItem ({} : AreaItems) "a"
        { name := "A", createdAt := 0, modifiedAt := 0, aliases := [], floorId := some "",
          humidityEntityId := none, icon := none, id := "a", picture := none,
          temperatureEntityId := none }
      let s ← s.delItem "a"
      s.getAreasForFloor "" : Except RegError (List AreaEntry)) with
      | .error (.keyError k) => k == "a"
      | _ => false) = true := by
  decide +kernel

end HALean.Registry
