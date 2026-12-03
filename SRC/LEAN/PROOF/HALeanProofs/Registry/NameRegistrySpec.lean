/-
  What `normalized_name_base_registry.py` (with `BaseRegistryItems.__setitem__`
  and `__delitem__` from `registry.py`) does, as theorems about
  `NameRegistry.lean`.

  `normalize_name`
  * `normalizeName_idem`: normalizing twice is normalizing once.
  * `normalizeName_no_space`: the result never contains a space.
  * `normalizeName_append_space`, `getByName_ignores_spaces`: trailing spaces
    do not matter, to a name or to a lookup by name.
  * `normalizeName_append`: it works character by character.

  The container (`NNItems.Inv`: the `_normalized_names` index is exactly the
  stored entries keyed by their normalized names, and no two keys share one)
  * `setItem_new_key`: a new key is stored and its name indexed, other keys
    unchanged (`create` does this after checking the name is free).
  * `setItem_existing` / `setItem_name_in_use`: replacing an existing key's
    entry succeeds when its normalized name is unchanged or free, and raises
    `ValueError("The name X (x) is already in use")` otherwise.
  * `setItem_rename_conflict`: so renaming one entry to the name of another
    always raises.
  * `delItem_existing`, `delItem_missing`: deleting removes the key from the
    data and the name index and leaves the rest consistent; a missing key is a
    `KeyError`.

  `generate_id_from_name`
  * `generateIdFromName_sound`: the id is unused, and is the slug or the slug
    with a numeric suffix.
  * `generateIdFromName_free`, `generateIdFromName_second`: the slug itself if
    free, otherwise `slug_2` if that is free.

  Not covered: casefold of non-ASCII text (the model folds ASCII only).
-/
import PROOF.HALeanProofs.Registry.NameRegistryProofs

namespace HALean.Registry
open NNItems

/-! ## `normalize_name` -/

/-- Python: `"Living  Room".casefold().replace(" ", "") == "livingroom"`. -/
example : normalizeName "Living  Room" = "livingroom" := by decide +kernel

/-- Python: `normalize_name(normalize_name(s)) == normalize_name(s)`. -/
theorem normalizeName_idem_spec (s : String) :
    normalizeName (normalizeName s) = normalizeName s := normalizeName_idem s

/-- A lookup by name ignores spaces: `get_by_name("Kitchen ")` finds what
`get_by_name("Kitchen")` finds. -/
theorem getByName_ignores_spaces {E : Type} [NNEntry E] (it : NNItems E) (n : String) :
    it.getByName (n ++ " ") = it.getByName n := by
  simp [NNItems.getByName, normalizeName_append_space]

/-! ## `__setitem__` and `__delitem__` -/

/-- After `items[key] = entry` for a stored key succeeds, the container is
still consistent (so no other entry has the new name). -/
theorem setItem_inv_existing {E : Type} [NNEntry E] (it it' : NNItems E) (h : it.Inv)
    (key : String) (e old : E) (hk : it.data.get? key = some old)
    (hok : it.setItem key e = .ok it') : it'.Inv := by
  by_cases hn : NNEntry.normalizedName e = NNEntry.normalizedName old ∨
      it.names.get? (NNEntry.normalizedName e) = none
  · obtain ⟨it2, h2, hi, _⟩ := setItem_existing it h key e old hk hn
    rw [h2] at hok; cases hok; exact hi
  · rw [not_or] at hn
    rw [setItem_name_in_use it key e old hk hn.1 hn.2] at hok
    cases hok

/-- Renaming a stored entry to the normalized name of a different stored entry
raises `ValueError`, naming the new name and its normalized form. -/
theorem setItem_rename_conflict {E : Type} [NNEntry E] (it : NNItems E) (h : it.Inv)
    (k₁ k₂ : String) (e old other : E) (hk : k₁ ≠ k₂)
    (h1 : it.data.get? k₁ = some old) (h2 : it.data.get? k₂ = some other)
    (hn : NNEntry.normalizedName e = NNEntry.normalizedName other) :
    it.setItem k₁ e = .error (.valueError
      s!"The name {NNEntry.name e} ({NNEntry.normalizedName e}) is already in use") := by
  have hne : NNEntry.normalizedName e ≠ NNEntry.normalizedName old := by
    intro heq
    exact hk (h.unique k₁ k₂ old other h1 h2 (heq.symm.trans hn))
  refine setItem_name_in_use it k₁ e old h1 hne ?_
  rw [hn, h.names_of_data k₂ other h2]
  simp

/-- `items[key] = entry` of a new key keeps the container consistent when the
name is free (what `async_create` checks first), stores the entry, and finds it
by its name. -/
theorem getByName_after_insert {E : Type} [NNEntry E] (it : NNItems E) (h : it.Inv)
    (key : String) (e : E) (hk : it.data.get? key = none)
    (hn : it.getByName (NNEntry.name e) = none) :
    ∃ it', it.setItem key e = .ok it' ∧ it'.Inv ∧ it'.data.get? key = some e ∧
      it'.getByName (NNEntry.name e) = some e ∧
      ∀ k, k ≠ key → it'.data.get? k = it.data.get? k := by
  obtain ⟨it', h1, h2, h3, h4⟩ := setItem_new_key it h key e hk hn
  refine ⟨it', h1, h2, ?_, ?_, ?_⟩
  · simp [h3, PyDict.get?_set]
  · show it'.names.get? (normalizeName (NNEntry.name e)) = some e
    rw [h4, PyDict.get?_set]
    simp [NNEntry.normalizedName, NNEntry.name, NNBase.normalizedName]
  · intro k hkk; simp [h3, PyDict.get?_set, hkk]

/-- `del items[key]`: afterwards the key is gone from the data, the entry's
name is gone from the name index (so `get_by_name` no longer finds it), the
other keys are untouched and the container is consistent. -/
theorem delItem_spec {E : Type} [NNEntry E] (it : NNItems E) (h : it.Inv)
    (key : String) (old : E) (hk : it.data.get? key = some old) :
    ∃ it', it.delItem key = .ok it' ∧ it'.Inv ∧ it'.data.get? key = none ∧
      it'.getByName (NNEntry.name old) = none ∧
      ∀ k, k ≠ key → it'.data.get? k = it.data.get? k := by
  obtain ⟨it', h1, h2, h3, h4, h5⟩ := delItem_existing it h key old hk
  exact ⟨it', h1, h2, h3, h4, h5⟩

/-! ## `generate_id_from_name` -/

theorem genLoop_sound {E : Type} (data : PyDict E) (base : String) :
    ∀ (fuel : Nat) (s : String) (t : Nat) (r : String),
    genLoop data base s t fuel = some r →
      data.contains r = false ∧ (r = s ∨ ∃ n : Nat, r = base ++ "_" ++ toString n) := by
  intro fuel
  induction fuel with
  | zero => intro s t r h; simp [genLoop] at h
  | succ f ih =>
    intro s t r h
    unfold genLoop at h
    by_cases hc : data.contains s = true
    · simp only [hc, ite_true] at h
      obtain ⟨h1, h2⟩ := ih _ _ r h
      refine ⟨h1, ?_⟩
      rcases h2 with h2 | ⟨n, h2⟩
      · exact Or.inr ⟨t + 1, h2⟩
      · exact Or.inr ⟨n, h2⟩
    · simp only [hc, if_false] at h
      cases h
      exact ⟨by simpa using hc, Or.inl rfl⟩

/-- Whatever `generate_id_from_name` returns is not yet a key, and is the slug
of the name or the slug followed by `_` and a number. -/
theorem generateIdFromName_sound {E : Type} (data : PyDict E) (name r : String)
    (h : generateIdFromName data name = .ok r) :
    data.contains r = false ∧ ∃ base, HALean.Automation.slugify? name = some base ∧
      (r = base ∨ ∃ n : Nat, r = base ++ "_" ++ toString n) := by
  unfold generateIdFromName at h
  cases hs : HALean.Automation.slugify? name with
  | none => simp [hs] at h
  | some base =>
    simp only [hs] at h
    cases hg : genLoop data base base 1 (data.length + 1) with
    | none => simp [hg] at h
    | some s =>
      simp only [hg] at h
      have : s = r := by cases h; rfl
      subst this
      obtain ⟨h1, h2⟩ := genLoop_sound data base _ _ _ _ hg
      exact ⟨h1, base, rfl, h2⟩

/-- Python: `generate_id_from_name("Living Room")` is `"living_room"` when that
id is free. -/
theorem generateIdFromName_free {E : Type} (data : PyDict E) (name base : String)
    (hs : HALean.Automation.slugify? name = some base) (hf : data.contains base = false) :
    generateIdFromName data name = .ok base := by
  unfold generateIdFromName
  simp [hs, genLoop, hf]
  rfl

/-- ... and `"living_room_2"` when only `"living_room"` is taken. -/
theorem generateIdFromName_second {E : Type} (data : PyDict E) (name base : String)
    (hs : HALean.Automation.slugify? name = some base) (hc : data.contains base = true)
    (hf : data.contains (base ++ "_" ++ toString 2) = false) :
    generateIdFromName data name = .ok (base ++ "_" ++ toString 2) := by
  have hlen : 1 ≤ data.length := by
    cases data with
    | nil => simp [PyDict.contains, PyDict.get?] at hc
    | cons _ _ => simp
  obtain ⟨n, hn⟩ : ∃ n, data.length + 1 = n + 2 := ⟨data.length - 1, by omega⟩
  unfold generateIdFromName
  simp only [hs]
  rw [hn]
  have hf' : data.contains (base ++ "_" ++ Nat.repr 2) = false := hf
  simp [genLoop, hc, hf']
  rfl

end HALean.Registry
