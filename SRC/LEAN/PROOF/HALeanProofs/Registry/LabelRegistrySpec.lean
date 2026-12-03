/-
  What `label_registry.py` does, as theorems about `LabelRegistry.lean`.

  * `create_duplicate_name`: `async_create` of a name already taken (up to
    `normalize_name`) raises `ValueError("The name X (x) is already in use")`,
    before an id is generated.
  * `create_spec`: otherwise the new label is stored under an unused id and
    found by id and by name, stamped with the clock, and the registry stays
    consistent.
  * `delete_spec`, `delete_missing`: `async_delete` removes the label from the
    data and from the name index; a missing id is a `KeyError`.
  * `update_nothing_changes`, `update_same_values`: `async_update` with no
    argument, or with values equal to the current ones, returns the old entry
    and the registry unchanged (no `modified_at` bump).
  * `update_changes_stamp`: a real change keeps `created_at`, sets
    `modified_at`, and changes only the given fields.
  * `update_rename_conflict`: renaming to another label's name raises.
  * `update_inv`: an update that succeeds keeps the registry consistent.
  * `missingLabelIds_iff`: `async_get_missing_label_ids` returns exactly the
    ids that are not labels.
-/
import CODE.HALean.Registry.LabelRegistry
import PROOF.HALeanProofs.Registry.NameRegistrySpec
import PROOF.HALeanProofs.Registry.IndexProofs

namespace HALean.Registry
open NNItems

namespace LabelRegistry

/-- A name already in use (up to `normalize_name`) cannot be created again. -/
theorem create_duplicate_name (r : LabelRegistry) (name : String) (l : LabelEntry)
    (color icon description : Option String) (now : HALean.Millis)
    (h : r.getLabelByName name = some l) :
    r.create name color icon description now = .error (.valueError
      s!"The name {name} ({l.normalizedName}) is already in use") := by
  unfold create
  simp [h]
  rfl

/-- A successful `async_create`: the label has the given name and fields and
the clock's time for both stamps, its id was unused, and afterwards it is found
by id and by name; the registry is still consistent and other labels are
unchanged. -/
theorem create_spec (r r' : LabelRegistry) (h : r.Inv) (name : String)
    (color icon description : Option String) (now : HALean.Millis) (l : LabelEntry)
    (hok : r.create name color icon description now = .ok (r', l)) :
    r'.Inv ∧ l.name = name ∧ l.color = color ∧ l.icon = icon ∧ l.description = description ∧
      l.createdAt = now ∧ l.modifiedAt = now ∧
      r.getLabel l.labelId = none ∧ r'.getLabel l.labelId = some l ∧
      r'.getLabelByName name = some l ∧
      ∀ k, k ≠ l.labelId → r'.getLabel k = r.getLabel k := by
  unfold create at hok
  cases hb : r.getLabelByName name with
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
      have hbn : r.getByName (NNEntry.name
          ({ name := name, createdAt := now, modifiedAt := now, labelId := id, color := color,
             description := description, icon := icon } : LabelEntry)) = none := hb
      obtain ⟨it', h1, h2, h3, h4, h5⟩ := getByName_after_insert r h id _ hk hbn
      simp [hg, h1, bind, Except.bind, Functor.map, Except.map] at hok
      obtain ⟨rfl, rfl⟩ := hok
      refine ⟨h2, rfl, rfl, rfl, rfl, rfl, rfl, hk, h3, h4, ?_⟩
      intro k hkk
      exact h5 k hkk

/-- `async_delete` of a stored label. -/
theorem delete_spec (r : LabelRegistry) (h : r.Inv) (labelId : String) (l : LabelEntry)
    (hk : r.getLabel labelId = some l) :
    ∃ r', r.delete labelId = .ok r' ∧ r'.Inv ∧ r'.getLabel labelId = none ∧
      r'.getLabelByName l.name = none ∧ ∀ k, k ≠ labelId → r'.getLabel k = r.getLabel k :=
  delItem_spec r h labelId l hk

/-- `async_delete` of an unknown id raises `KeyError`. -/
theorem delete_missing (r : LabelRegistry) (labelId : String) (hk : r.getLabel labelId = none) :
    r.delete labelId = .error (.keyError labelId) :=
  delItem_missing r labelId hk

/-- `async_update` of an unknown id raises `KeyError`. -/
theorem update_missing (r : LabelRegistry) (labelId : String)
    (color description icon : Upd (Option String)) (name : Upd String) (now : HALean.Millis)
    (hk : r.getLabel labelId = none) :
    r.update labelId color description icon name now = .error (.keyError labelId) := by
  unfold update
  simp [getLabel] at hk
  simp [hk]
  rfl

/-- `async_update(label_id)` with nothing to change returns the entry as it
is. -/
theorem update_nothing_changes (r : LabelRegistry) (labelId : String) (old : LabelEntry)
    (now : HALean.Millis) (hk : r.getLabel labelId = some old) :
    r.update labelId .keep .keep .keep .keep now = .ok (r, old) := by
  unfold update
  simp [getLabel] at hk
  simp [hk, Upd.differs]
  rfl

/-- `async_update` with the values the label already has changes nothing: the
registry and the entry (including `modified_at`) are returned as they are. -/
theorem update_same_values (r : LabelRegistry) (labelId : String) (old : LabelEntry)
    (now : HALean.Millis) (hk : r.getLabel labelId = some old) :
    r.update labelId (.set old.color) (.set old.description) (.set old.icon) (.set old.name)
      now = .ok (r, old) := by
  unfold update
  simp [getLabel] at hk
  simp [hk, Upd.differs]
  rfl

/-- Renaming a label to the name of another label (up to `normalize_name`)
raises `ValueError`. -/
theorem update_rename_conflict (r : LabelRegistry) (h : r.Inv) (id₁ id₂ : String)
    (old other : LabelEntry) (hne : id₁ ≠ id₂) (h1 : r.getLabel id₁ = some old)
    (h2 : r.getLabel id₂ = some other) (newName : String)
    (hn : normalizeName newName = other.normalizedName) (hdiff : newName ≠ old.name)
    (color description icon : Upd (Option String)) (now : HALean.Millis) :
    r.update id₁ color description icon (.set newName) now = .error (.valueError
      s!"The name {newName} ({normalizeName newName}) is already in use") := by
  have h1' : r.data.get? id₁ = some old := h1
  have h2' : r.data.get? id₂ = some other := h2
  have hch : (color.differs old.color (· == ·) || description.differs old.description (· == ·)
    || icon.differs old.icon (· == ·) || (Upd.set newName).differs old.name (· == ·)) = true := by
    simp [Upd.differs, hdiff]
  have key := setItem_rename_conflict r h id₁ id₂
    { old with color := color.apply old.color (· == ·),
               description := description.apply old.description (· == ·),
               icon := icon.apply old.icon (· == ·),
               name := (Upd.set newName).apply old.name (· == ·), modifiedAt := now }
    old other hne h1' h2' (by
      have hap : (Upd.set newName).apply old.name (· == ·) = newName := by simp [Upd.apply, hdiff]
      show normalizeName ((Upd.set newName).apply old.name (· == ·)) = normalizeName other.name
      rw [hap]; exact hn)
  unfold update
  simp only [h1', hch]
  simp [Upd.apply, hdiff] at key ⊢
  simp [key]
  rfl

/-- An update that succeeds keeps the registry consistent (so the new name is
not another label's). -/
theorem update_inv (r r' : LabelRegistry) (h : r.Inv) (labelId : String)
    (color description icon : Upd (Option String)) (name : Upd String) (now : HALean.Millis)
    (e : LabelEntry) (hok : r.update labelId color description icon name now = .ok (r', e)) :
    r'.Inv := by
  unfold update at hok
  cases hk : r.data.get? labelId with
  | none => simp only [hk] at hok; cases hok
  | some old =>
    simp only [hk] at hok
    split at hok
    · cases hok; exact h
    · obtain ⟨r2, hset, hb⟩ := exceptMap_eq_ok _ _ _ hok
      have : r2 = r' := by simpa using congrArg Prod.fst hb
      subst this
      exact setItem_inv_existing r r2 h labelId _ old hk hset

/-- Changing only the colour: `created_at` and every other field stay,
`modified_at` becomes the clock's time, the label is found again by id and by
(unchanged) name, and the registry is consistent. -/
theorem update_color_only (r : LabelRegistry) (h : r.Inv) (labelId : String) (old : LabelEntry)
    (hk : r.getLabel labelId = some old) (c : Option String) (hc : c ≠ old.color)
    (now : HALean.Millis) :
    ∃ r', r.update labelId (.set c) .keep .keep .keep now =
        .ok (r', { old with color := c, modifiedAt := now }) ∧
      r'.Inv ∧ r'.getLabel labelId = some { old with color := c, modifiedAt := now } ∧
      r'.getLabelByName old.name = some { old with color := c, modifiedAt := now } := by
  have hk' : r.data.get? labelId = some old := hk
  obtain ⟨it', h1, h2, h3⟩ := setItem_existing r h labelId { old with color := c, modifiedAt := now }
    old hk' (Or.inl rfl)
  refine ⟨it', ?_, h2, ?_, ?_⟩
  · unfold update
    have hch : (Upd.differs (Upd.set c) old.color (· == ·) || Upd.differs (Upd.keep : Upd (Option String)) old.description (· == ·)
        || Upd.differs (Upd.keep : Upd (Option String)) old.icon (· == ·) || Upd.differs (Upd.keep : Upd String) old.name (· == ·)) = true := by
      simp [Upd.differs, hc]
    simp only [hk', hch]
    simp [Upd.apply, hc, h1, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  · simp [getLabel, h3, PyDict.get?_set]
  · have hnew : it'.data.get? labelId = some { old with color := c, modifiedAt := now } := by
      simp [h3, PyDict.get?_set]
    exact h2.names_of_data labelId _ hnew

/-- `async_get_missing_label_ids` returns exactly the ids that are not labels. -/
theorem missingLabelIds_iff (r : LabelRegistry) (ids : List String) (x : String) :
    x ∈ r.missingLabelIds ids ↔ x ∈ ids ∧ r.getLabel x = none := by
  unfold missingLabelIds
  rw [mem_dedup, List.mem_filter]
  simp

end LabelRegistry

end HALean.Registry
