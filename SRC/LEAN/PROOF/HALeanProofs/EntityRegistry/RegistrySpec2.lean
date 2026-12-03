/-
  More specifications of `HALean/EntityRegistry/Registry.lean`: creation,
  removal and the update path.

  * `createEntity_spec`: the entry `async_get_or_create` builds for a new unique id
    has that `platform` and `unique_id`, is registered under an entity id that
    was free, and `createEntity_keeps_wf` keeps the indexes in step with the
    entity map.
  * `remove_missing`, `remove_unregisters`, `remove_getEntityId`,
    `remove_records_deleted`, `remove_keeps_wf`: `async_remove` ignores an
    unknown id, otherwise the entity is gone from every index and lookup by
    its unique id finds nothing, and a `DeletedRegistryEntry` is kept under
    `(domain, platform, unique_id)`.
  * `updateEntityCore_missing`: updating an unregistered id raises `KeyError`.
  * `updateEntityCore_new_unique_id_taken`: the exact error for a `new_unique_id`
    already used by another entity.
-/
import PROOF.HALeanProofs.EntityRegistry.IdSpec

open HALean.Core

namespace HALean.EntityRegistry
open Registry

theorem bind_eq_ok {α β ε : Type} (x : Except ε α) (f : α → Except ε β) (y : β) :
    (x >>= f) = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x <;> simp [bind, Except.bind]

/-! ## creation -/

theorem generateEntityIdFor_ok (env : Env) (r : Registry) (areaId cur deviceId : Option String)
    (domain : String) (hen : Bool) (name objectIdBase : Option String) (platform : String)
    (reserved : Option (List String)) (sugg : Option String) (uid res : String)
    (h : generateEntityIdFor env r areaId cur deviceId domain hen name objectIdBase platform
      reserved sugg uid = .ok res) :
    ((r.entities.contains res = false ∧ env.statesTaken.contains (lowerAscii res) = false) ∨
      cur = some res) ∧ (reserved.any (·.contains res)) = false := by
  unfold generateEntityIdFor at h
  rw [bind_eq_ok] at h
  obtain ⟨v, -, h⟩ := h
  exact getAvailableEntityId_ok_spec _ _ _ _ _ _ _ h

theorem entityIdForNew_ok (env : Env) (r : Registry) (restored areaId deviceId : Option String)
    (domain : String) (hen : Bool) (name objectIdBase : Option String) (platform : String)
    (sugg : Option String) (uid eid : String)
    (h : entityIdForNew env r restored areaId deviceId domain hen name objectIdBase platform sugg uid
      = .ok eid) :
    restored = some eid ∨ (restored = none ∧ r.entities.contains eid = false) := by
  unfold entityIdForNew at h
  cases restored with
  | some e => simp [pure, Except.pure] at h; left; rw [h]
  | none =>
    right
    refine ⟨rfl, ?_⟩
    have := generateEntityIdFor_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    rcases this.1 with h1 | h1
    · exact h1.1
    · cases h1

/-- **What `async_get_or_create` creates.** The entry has the requested `platform` and
`unique_id`; its entity id was not registered (it is the restored id of a deleted
entry when that is free again, else a freshly generated free one); and it is
added to the entity map under that id. -/
theorem createEntity_spec (env : Env) (r : Registry) (domain platform uniqueId : String)
    (a : CreateArgs) (cid : Upd (Option String)) (sf : Upd Nat) (newId : String)
    (r' : Registry) (e : Entry)
    (h : createEntity env r domain platform uniqueId a cid sf newId = .ok (r', e)) :
    e.uniqueId = uniqueId ∧ e.platform = platform ∧ r.entities.contains e.entityId = false ∧
      r'.entities = r.entities.setItem e.entityId e := by
  unfold createEntity at h
  rw [bind_eq_ok] at h
  obtain ⟨-, -, h⟩ := h
  try dsimp only at h
  rw [bind_eq_ok] at h
  obtain ⟨dav, hdav, h⟩ := h
  try dsimp only at h
  rw [bind_eq_ok] at h
  obtain ⟨eid, heid, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨ounp, -, h⟩ := h
  try dsimp only at h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨rfl, rfl, ?_, rfl⟩
  rcases entityIdForNew_ok _ _ _ _ _ _ _ _ _ _ _ _ _ heid with h1 | h1
  · cases hd : assocGet r.deleted (domain, platform, uniqueId) with
    | none => simp [hd, restoreDeleted] at h1
    | some d =>
      simp only [hd, restoreDeleted] at h1 hdav
      by_cases hv : dav = true
      · simp only [hv, ↓reduceIte, Option.some.injEq] at h1
        subst h1
        let r2 : Registry := ⟨r.entities, assocDel r.deleted (domain, platform, uniqueId), r.entityIdParts⟩
        have hav' : entityIdAvailable env r2 d.entityId = .ok true := by
          simpa [deletedAvailable, hv, r2] using hdav
        exact (entityIdAvailable_true env _ d.entityId hav').1
      · simp [hv] at h1
  · exact h1.2

/-- **Creating keeps the indexes in step with the entity map**, when the new entry's
`(domain, platform, unique_id)` and uuid are not in use and it is well formed. -/
theorem createEntity_keeps_wf (env : Env) (r : Registry) (domain platform uniqueId : String)
    (a : CreateArgs) (cid : Upd (Option String)) (sf : Upd Nat) (newId : String)
    (r' : Registry) (e : Entry)
    (h : createEntity env r domain platform uniqueId a cid sf newId = .ok (r', e))
    (hw : r.entities.WF) (hewf : e.WF) (hkey : r.entities.getEntityId e.key = none)
    (hid : r.entities.getEntry e.id = none) : r'.entities.WF := by
  obtain ⟨-, -, -, hr⟩ := createEntity_spec _ _ _ _ _ _ _ _ _ _ _ h
  rw [hr]
  refine Items.setItem_wf _ hw _ _ rfl hewf ?_ ?_
  · intro k' e' h1 _ hk
    have := (hw.index e.key k').mpr ⟨k', e', h1, hk, rfl⟩
    unfold Items.getEntityId at hkey
    rw [hkey] at this
    cases this
  · intro k' e' h1 _ hi
    have := (hw.entryIds e.id e').mpr ⟨k', e', h1, hi, rfl⟩
    unfold Items.getEntry at hid
    rw [hid] at this
    cases this

/-! ## removal -/

theorem remove_missing (r : Registry) (now : Nat) (eid : String)
    (h : r.entities.contains eid = false) : r.remove now eid = r := by
  unfold remove
  have : r.entities.get? eid = none := by
    unfold Items.contains at h; unfold Items.get?
    simpa using h
  simp [this]

theorem remove_unregisters (r : Registry) (now : Nat) (eid : String) :
    (r.remove now eid).isRegistered eid = false := by
  unfold remove
  cases hg : r.entities.get? eid with
  | none =>
    simp only [hg]
    unfold isRegistered Items.contains
    unfold Items.get? at hg
    simp [hg]
  | some e =>
    simp only [hg]
    unfold isRegistered Items.contains
    rw [Items.delItem_data, assocGet_assocDel]
    simp

/-- **After `async_remove` the entity is found through no index**: not by its unique id,
not by its uuid. -/
theorem remove_getEntityId (r : Registry) (hw : r.entities.WF) (now : Nat) (eid : String)
    (e : Entry) (he : r.entities.get? eid = some e) :
    (r.remove now eid).getEntityId e.domain e.platform e.uniqueId = none ∧
      (r.remove now eid).entities.getEntry e.id = none := by
  unfold remove
  simp only [he]
  exact ⟨Items.getEntityId_delItem r.entities hw eid e he,
    Items.getEntry_delItem r.entities hw eid e he⟩

theorem remove_keeps_wf (r : Registry) (hw : r.entities.WF) (now : Nat) (eid : String) :
    (r.remove now eid).entities.WF := by
  unfold remove
  cases hg : r.entities.get? eid with
  | none => simpa [hg] using hw
  | some e => simpa [hg] using Items.delItem_wf _ hw eid

/-- **Removed entities are remembered**: a `DeletedRegistryEntry` under the entity's
`(domain, platform, unique_id)`, orphaned (stamped `now`) when it had no config entry. -/
theorem remove_records_deleted (r : Registry) (now : Nat) (eid : String) (e : Entry)
    (he : r.entities.get? eid = some e) :
    ∃ d, assocGet (r.remove now eid).deleted e.key = some d ∧ d.entityId = eid ∧
      d.uniqueId = e.uniqueId ∧ d.platform = e.platform ∧ d.id = e.id ∧
      d.orphanedTimestamp = (if (truthy e.configEntryId).isSome then none else some now) := by
  unfold remove
  simp only [he, assocGet_assocSet, ↓reduceIte]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## update -/

theorem updateEntityCore_missing (env : Env) (r : Registry) (eid : String) (a : UpdateArgs)
    (h : r.entities.get? eid = none) : updateEntityCore env r eid a = .error (.keyError eid) := by
  unfold updateEntityCore
  simp [h, bind, Except.bind]
  rfl

/-- **A taken `new_unique_id` is refused** with the upstream message. -/
theorem updateEntityCore_new_unique_id_taken (env : Env) (r : Registry) (eid : String)
    (old : Entry) (u c : String) (hold : r.entities.get? eid = some old)
    (hc : truthy (r.getEntityId old.domain old.platform u) = some c) :
    updateEntityCore env r eid { newUniqueId := .val u } =
      .error (.valueError s!"Unique id '{u}' is already in use by '{c}'") := by
  unfold updateEntityCore
  simp [hold, updChanged, ignoreCompositeDeviceId, Upd.truthy, Upd.isUndefined, validateItem,
    bind, Except.bind, pure, Except.pure, hc, throw, throwThe, MonadExceptOf.throw]

end HALean.EntityRegistry
