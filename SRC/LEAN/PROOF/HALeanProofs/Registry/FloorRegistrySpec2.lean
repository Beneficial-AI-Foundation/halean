/-
  What `FloorRegistry`'s public methods do (`floor_registry.py`), on top of the
  container theorems in `FloorRegistrySpec.lean`.

  * `getFloorsForAlias_spec`: `get_floors_for_alias(a)` gives exactly the
    stored floors one of whose aliases normalizes like `a`.
  * `create_duplicate_name`, `create_spec`, `create_alias_lookup`:
    `async_create` of a taken name (up to `normalize_name`) raises; otherwise
    the floor is stored under an unused id and found by id, by name and by
    each alias.
  * `delete_spec`, `delete_missing`: `async_delete` removes the floor from the
    data, the name index and the alias index; a missing id is a `KeyError`.
  * `update_missing`, `update_nothing_changes`, `update_same_values`,
    `update_inv`: `async_update` of a missing id raises `KeyError`; with
    nothing (or nothing new) to change it returns the old entry; a successful
    update keeps the container consistent.
  * `reorder_error`, `reorder_spec`: `async_reorder` raises `ValueError`
    unless the ids are exactly the existing ids; otherwise the lookups and
    indices are unchanged and distinct ids give exactly that order.
-/
import PROOF.HALeanProofs.Registry.FloorRegistrySpec

namespace HALean.Registry
open NNItems

namespace FloorItems

/-- `get_floors_for_alias(alias)` on a consistent container succeeds and gives
exactly the stored floors one of whose aliases normalizes like `alias`. -/
theorem getFloorsForAlias_spec (s : FloorItems) (h : Inv s) (alias : String) :
    ∃ L, s.getFloorsForAlias alias = .ok L ∧
      ∀ x, x ∈ L ↔ (∃ k, s.data.get? k = some x) ∧ normalizeName alias ∈ aliasProj x := by
  obtain ⟨L, hL, hx⟩ := entriesOfIndex_ok s.data s.aliasesIndex (normalizeName alias) (by
    intro k hk
    obtain ⟨e, he, _⟩ := (h.2 _ k).1 hk
    exact ⟨e, he⟩)
  refine ⟨L, hL, ?_⟩
  intro x
  rw [hx]
  constructor
  · rintro ⟨k, hk, hx'⟩
    obtain ⟨e, he, hm⟩ := (h.2 _ k).1 hk
    rw [hx'] at he; cases he
    exact ⟨⟨k, hx'⟩, hm⟩
  · rintro ⟨⟨k, hk⟩, hm⟩
    exact ⟨k, (h.2 _ k).2 ⟨x, hk, hm⟩, hk⟩

end FloorItems

namespace FloorRegistry
open FloorItems

/-- A name already in use (up to `normalize_name`) cannot be created again. -/
theorem create_duplicate_name (r : FloorRegistry) (name : String) (f : FloorEntry)
    (aliases : Option StrSet) (icon : Option String) (level : Option Int) (now : HALean.Millis)
    (h : r.getFloorByName name = some f) :
    r.create name aliases icon level now = .error (.valueError
      s!"The name {name} ({f.normalizedName}) is already in use") := by
  unfold create
  simp [h]
  rfl

/-- A successful `async_create`: the floor has the given fields and the clock's
time for both stamps, its id was unused, afterwards it is found by id and by
name, the registry is consistent and other floors are unchanged. -/
theorem create_spec (r r' : FloorRegistry) (h : Inv r) (name : String)
    (aliases : Option StrSet) (icon : Option String) (level : Option Int) (now : HALean.Millis)
    (f : FloorEntry) (hok : r.create name aliases icon level now = .ok (r', f)) :
    Inv r' ∧ f.name = name ∧ f.aliases = aliases.getD [] ∧ f.icon = icon ∧ f.level = level ∧
      f.createdAt = now ∧ f.modifiedAt = now ∧
      r.getFloor f.floorId = none ∧ r'.getFloor f.floorId = some f ∧
      r'.getFloorByName name = some f ∧
      ∀ k, k ≠ f.floorId → r'.getFloor k = r.getFloor k := by
  unfold create at hok
  cases hb : r.getFloorByName name with
  | some l' => simp only [hb] at hok; cases hok
  | none =>
    simp only [hb] at hok
    cases hg : r.generateId name with
    | error e => simp only [hg] at hok; cases hok
    | ok id =>
      have hid := (generateIdFromName_sound r.data name id hg).1
      have hk : r.data.get? id = none := by
        cases hh : r.data.get? id
        · rfl
        · simp [PyDict.contains, hh] at hid
      have hbn : r.names.get? (NNEntry.normalizedName
          ({ aliases := aliases.getD [], icon := icon, floorId := id, name := name,
             level := level, createdAt := now, modifiedAt := now } : FloorEntry)) = none := hb
      obtain ⟨s', h1, h2, h3⟩ := FloorItems.setItem_new_key r h id _ hk hbn
      simp [hg, h1, bind, Except.bind, Functor.map, Except.map] at hok
      obtain ⟨rfl, rfl⟩ := hok
      have hdata : r'.data.get? id = some { aliases := aliases.getD [], icon := icon, floorId := id, name := name, level := level, createdAt := now, modifiedAt := now } := by
        simp [h3, PyDict.get?_set]
      refine ⟨h2, rfl, rfl, rfl, rfl, rfl, rfl, hk, hdata, ?_, ?_⟩
      · exact h2.1.names_of_data id _ hdata
      · intro k hkk; simp [getFloor, h3, PyDict.get?_set, hkk]

/-- After a successful `async_create`, `async_get_floors_by_alias` finds the
new floor under each of its aliases (in any spelling with the same normalized
name). -/
theorem create_alias_lookup (r r' : FloorRegistry) (h : Inv r) (name : String)
    (aliases : Option StrSet) (icon : Option String) (level : Option Int) (now : HALean.Millis)
    (f : FloorEntry) (hok : r.create name aliases icon level now = .ok (r', f)) :
    ∀ a ∈ f.aliases, ∃ L, r'.getFloorsByAlias a = .ok L ∧ f ∈ L := by
  obtain ⟨hr', _, _, _, _, _, _, _, hget, _⟩ := create_spec r r' h name aliases icon level now f hok
  intro a ha
  obtain ⟨L, hL, hx⟩ := getFloorsForAlias_spec r' hr' a
  exact ⟨L, hL, (hx f).2 ⟨⟨_, hget⟩, List.mem_map_of_mem ha⟩⟩

/-- `async_delete` of a stored floor. -/
theorem delete_spec (r : FloorRegistry) (h : Inv r) (floorId : String) (f : FloorEntry)
    (hk : r.getFloor floorId = some f) :
    ∃ r', r.delete floorId = .ok r' ∧ Inv r' ∧ r'.getFloor floorId = none ∧
      r'.names.get? (NNEntry.normalizedName f) = none ∧ (∀ v, ¬ idxMem r'.aliasesIndex v floorId) ∧
      ∀ k, k ≠ floorId → r'.getFloor k = r.getFloor k :=
  FloorItems.delItem_spec r h floorId f hk

/-- `async_delete` of an unknown id raises `KeyError`. -/
theorem delete_missing (r : FloorRegistry) (floorId : String) (hk : r.getFloor floorId = none) :
    r.delete floorId = .error (.keyError floorId) := by
  show FloorItems.ops.delItem r floorId = _
  simp only [ItemOps.delItem, FloorItems.ops]
  unfold FloorItems.unindex
  have : r.toNNItems.unindexBase floorId none = .error (.keyError floorId) := by
    simp [NNItems.unindexBase, getFloor] at *
    simp [hk]
    rfl
  rw [this]
  rfl

/-- `async_update` of an unknown id raises `KeyError`. -/
theorem update_missing (r : FloorRegistry) (floorId : String)
    (aliases : Upd StrSet) (icon : Upd (Option String)) (level : Upd (Option Int))
    (name : Upd String) (now : HALean.Millis) (hk : r.getFloor floorId = none) :
    r.update floorId aliases icon level name now = .error (.keyError floorId) := by
  unfold update
  simp [getFloor] at hk
  simp [hk]
  rfl

/-- `async_update(floor_id)` with nothing to change returns the entry as it is. -/
theorem update_nothing_changes (r : FloorRegistry) (floorId : String) (old : FloorEntry)
    (now : HALean.Millis) (hk : r.getFloor floorId = some old) :
    r.update floorId .keep .keep .keep .keep now = .ok (r, old) := by
  unfold update
  simp [getFloor] at hk
  simp [hk, Upd.differs]
  rfl

/-- `async_update` with the values the floor already has changes nothing (aliases
are compared as sets): no new `modified_at`. -/
theorem update_same_values (r : FloorRegistry) (floorId : String) (old : FloorEntry)
    (now : HALean.Millis) (hk : r.getFloor floorId = some old) :
    r.update floorId (.set old.aliases) (.set old.icon) (.set old.level) (.set old.name)
      now = .ok (r, old) := by
  unfold update
  simp [getFloor] at hk
  simp [hk, Upd.differs, setEq_refl]
  rfl

/-- A successful update keeps the registry consistent. -/
theorem update_inv (r r' : FloorRegistry) (h : Inv r) (floorId : String)
    (aliases : Upd StrSet) (icon : Upd (Option String)) (level : Upd (Option Int))
    (name : Upd String) (now : HALean.Millis) (e : FloorEntry)
    (hok : r.update floorId aliases icon level name now = .ok (r', e)) : Inv r' := by
  unfold update at hok
  cases hk : r.data.get? floorId with
  | none => simp only [hk] at hok; cases hok
  | some old =>
    simp only [hk] at hok
    split at hok
    · cases hok; exact h
    · obtain ⟨r2, hset, hb⟩ := exceptMap_eq_ok _ _ _ hok
      have : r2 = r' := by simpa using congrArg Prod.fst hb
      subst this
      exact FloorItems.setItem_inv_existing r r2 h floorId _ old hk hset

/-- `async_reorder` with ids that are not exactly the existing ids raises
`ValueError`. -/
theorem reorder_error (r : FloorRegistry) (floorIds : List String)
    (h : setEq floorIds r.data.keys = false) :
    r.reorder floorIds = .error (.valueError
      "The floor_ids list must contain all existing floor IDs exactly once") := by
  unfold reorder
  rw [reorderData_error _ _ _ h]
  rfl

/-- `async_reorder` with exactly the existing ids: every lookup is unchanged,
and for distinct ids the registry lists the floors in the given order. -/
theorem reorder_spec (r : FloorRegistry) (floorIds : List String)
    (h : setEq floorIds r.data.keys = true) :
    ∃ r', r.reorder floorIds = .ok r' ∧ (∀ k, r'.getFloor k = r.getFloor k) ∧
      (floorIds.Nodup → r'.data.keys = floorIds) ∧ r'.names = r.names ∧
      r'.aliasesIndex = r.aliasesIndex := by
  obtain ⟨d', h1, h2, h3⟩ := reorderData_spec r.data floorIds
    "The floor_ids list must contain all existing floor IDs exactly once" h
  refine ⟨{ r with data := d' }, ?_, h2, h3, rfl, rfl⟩
  unfold reorder
  rw [h1]
  rfl

end FloorRegistry

end HALean.Registry
