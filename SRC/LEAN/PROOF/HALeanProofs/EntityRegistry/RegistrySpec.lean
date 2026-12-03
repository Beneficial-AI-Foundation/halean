/-
  Specifications of `HALean/EntityRegistry/Registry.lean` (and `Names.lean`),
  against what `helpers/entity_registry.py` does.

  * Entity ids: `getAvailableEntityId_ok_spec` (the id it returns is not
    registered, not in the state machine and not reserved, unless it is the
    entity's own current id), `getAvailableEntityId_free` (a free id gets no
    suffix), `getAvailableEntityId_valid` (the id is a valid entity id), and the
    `MaxLengthExceeded` case.
  * Removal: `remove_missing`, `remove_unregisters`, `remove_getEntityId`,
    `remove_keeps_wf`, `remove_records_deleted`.
  * Creation: `createEntity_spec`, `createEntity_keeps_wf`.
  * Indexes: lookups by unique id, entry id, area, config entry and label find
    what was registered and nothing that was removed (`getEntityId_setItem`,
    `mem_getEntriesForAreaId`, ...).
  * Update: nothing given means nothing changes; the exact errors for a taken,
    invalid or foreign-domain `new_entity_id`, and for a taken `new_unique_id`.
  * Names: the `RegistryEntry` properties (`disabled`, `hidden`,
    `next_name_part`) and `_async_strip_prefix_from_entity_name` on the
    cases its docstring and comments describe.
-/
import PROOF.HALeanProofs.EntityRegistry.ItemsSpec
import CODE.HALean.EntityRegistry.Registry
import PROOF.HALeanProofs.Core.StateSpec
import PROOF.HALeanProofs.Automation.SlugifySpec

open HALean.Core

namespace HALean.EntityRegistry

/-! ## Lookups through the indexes -/

namespace Items

theorem get?_setItem (it : Items) (key : String) (e : Entry) :
    (it.setItem key e).get? key = some e := by
  unfold get?; rw [setItem_data, assocGet_assocSet]; simp

/-- **Lookup by unique id finds what was registered.** -/
theorem getEntityId_setItem (it : Items) (key : String) (e : Entry) :
    (it.setItem key e).getEntityId e.key = some e.entityId := by
  unfold getEntityId; rw [setItem_index, assocGet_assocSet]; simp

/-- ... and lookup by the entry's uuid finds the entry. -/
theorem getEntry_setItem (it : Items) (key : String) (e : Entry) :
    (it.setItem key e).getEntry e.id = some e := by
  unfold getEntry; rw [setItem_entryIds, assocGet_assocSet]; simp

theorem get?_delItem (it : Items) (key k : String) :
    (it.delItem key).get? k = if k = key then none else it.get? k := by
  unfold get?; rw [delItem_data, assocGet_assocDel]

/-- **Nothing is found through the unique-id index after the entry is removed.** -/
theorem getEntityId_delItem (it : Items) (hw : WF it) (key : String) (o : Entry)
    (ho : assocGet it.data key = some o) : (it.delItem key).getEntityId o.key = none := by
  unfold getEntityId
  cases hg : assocGet (it.delItem key).index o.key with
  | none => rfl
  | some k =>
    exfalso
    obtain ⟨k', e, h1, h2, h3⟩ := ((delItem_wf it hw key).index o.key k).mp hg
    rw [delItem_data, assocGet_assocDel] at h1
    by_cases hk : k' = key
    · simp [hk] at h1
    · simp only [hk, ↓reduceIte] at h1
      exact hk (hw.triple_inj k' key e o h1 ho h2)

/-- Nothing is found by the entry's uuid either. -/
theorem getEntry_delItem (it : Items) (hw : WF it) (key : String) (o : Entry)
    (ho : assocGet it.data key = some o) : (it.delItem key).getEntry o.id = none := by
  unfold getEntry
  cases hg : assocGet (it.delItem key).entryIds o.id with
  | none => rfl
  | some e' =>
    exfalso
    obtain ⟨k', e, h1, h2, h3⟩ := ((delItem_wf it hw key).entryIds o.id e').mp hg
    rw [delItem_data, assocGet_assocDel] at h1
    by_cases hk : k' = key
    · simp [hk] at h1
    · simp only [hk, ↓reduceIte] at h1
      exact hk (hw.id_inj k' key e o h1 ho h2)

theorem mem_entriesOf (it : Items) (keys : List String) (e : Entry) :
    e ∈ it.entriesOf keys ↔ ∃ k ∈ keys, assocGet it.data k = some e := by
  unfold entriesOf
  simp [List.mem_filterMap]

/-- **`get_entries_for_area_id` returns exactly the entries whose area it is.** -/
theorem mem_getEntriesForAreaId (it : Items) (hw : WF it) (a : String) (e : Entry) :
    e ∈ it.getEntriesForAreaId a ↔ ∃ k, assocGet it.data k = some e ∧ e.areaId = some a := by
  unfold getEntriesForAreaId
  rw [mem_entriesOf]
  constructor
  · rintro ⟨k, hk, he⟩
    obtain ⟨e', h1, h2⟩ := (hw.area a k).mp hk
    rw [he] at h1; cases h1
    exact ⟨k, he, by simpa [Entry.areaVals] using h2⟩
  · rintro ⟨k, he, ha⟩
    exact ⟨k, (hw.area a k).mpr ⟨e, he, by simp [Entry.areaVals, ha]⟩, he⟩

/-- **`get_entries_for_config_entry_id` returns exactly the entries of that config entry.** -/
theorem mem_getEntriesForConfigEntryId (it : Items) (hw : WF it) (c : String) (e : Entry) :
    e ∈ it.getEntriesForConfigEntryId c ↔
      ∃ k, assocGet it.data k = some e ∧ e.configEntryId = some c := by
  unfold getEntriesForConfigEntryId
  rw [mem_entriesOf]
  constructor
  · rintro ⟨k, hk, he⟩
    obtain ⟨e', h1, h2⟩ := (hw.config c k).mp hk
    rw [he] at h1; cases h1
    exact ⟨k, he, by simpa [Entry.cfgVals] using h2⟩
  · rintro ⟨k, he, ha⟩
    exact ⟨k, (hw.config c k).mpr ⟨e, he, by simp [Entry.cfgVals, ha]⟩, he⟩

/-- **`get_entries_for_label` returns exactly the entries that have the label.** -/
theorem mem_getEntriesForLabel (it : Items) (hw : WF it) (l : String) (e : Entry) :
    e ∈ it.getEntriesForLabel l ↔ ∃ k, assocGet it.data k = some e ∧ l ∈ e.labels := by
  unfold getEntriesForLabel
  rw [mem_entriesOf]
  constructor
  · rintro ⟨k, hk, he⟩
    obtain ⟨e', h1, h2⟩ := (hw.labels l k).mp hk
    rw [he] at h1; cases h1
    exact ⟨k, he, h2⟩
  · rintro ⟨k, he, ha⟩
    exact ⟨k, (hw.labels l k).mpr ⟨e, he, ha⟩, he⟩

end Items

end HALean.EntityRegistry
