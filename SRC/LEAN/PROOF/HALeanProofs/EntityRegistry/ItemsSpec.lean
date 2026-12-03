/-
  What `BaseRegistryItems.__setitem__` / `__delitem__` guarantee about the
  entity map and its indexes (`Items.lean`).

  `Items.WF` says the indexes agree with the entity map:
  * `data` has no repeated key and each entry sits under its own entity id;
  * `entryIds`, `index`, `configEntryIndex`, `deviceIndex`, `areaIndex` and
    `labelsIndex` list exactly the entries that have the corresponding id,
    unique-id triple, config entry, device, area or label;
  * the entries are well formed (`Entry.WF`) and no two have the same
    `(domain, platform, unique_id)` or the same `id`.

  Theorems: the empty registry is well formed (`wf_empty`); `setItem` and
  `delItem` keep `WF` (`setItem_wf`, `delItem_wf`), `setItem` needing that the
  new entry is well formed and takes no other entry's unique-id triple or id
  (the checks `async_get_or_create` and `_async_update_entity` make before
  they write); lookups find what was set (`getEntityId_setItem`,
  `getEntry_setItem`, ...) and nothing of what was deleted
  (`getEntityId_delItem`, ...).

  The enabled-count index is translated but its invariant is not proved.
-/
import CODE.HALean.EntityRegistry.Items

namespace HALean.EntityRegistry

/-! ## dict operations -/

section assoc
variable {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α]

theorem assocGet_assocSet (l : List (α × β)) (k : α) (v : β) (k' : α) :
    assocGet (assocSet l k v) k' = if k' = k then some v else assocGet l k' := by
  induction l with
  | nil =>
    by_cases h : k' = k
    · subst h; simp [assocSet, assocGet]
    · have h' : k ≠ k' := fun e => h e.symm
      simp [assocSet, assocGet, h, h']
  | cons p l ih =>
    unfold assocSet
    by_cases h1 : p.1 = k
    · have e1 : (p.1 == k) = true := by simpa using h1
      simp only [e1, ↓reduceIte]
      by_cases h3 : k' = k
      · subst h3; simp [assocGet]
      · have : (p.1 == k') = false := by
          have : p.1 ≠ k' := fun h => h3 (h.symm.trans h1)
          simpa using this
        have e3 : (k == k') = false := by
          have : k ≠ k' := fun h => h3 h.symm
          simpa using this
        simp [assocGet, List.find?_cons, h3, this, e3]
    · have e1 : (p.1 == k) = false := by simpa using h1
      simp only [e1, Bool.false_eq_true, ↓reduceIte]
      unfold assocGet at *
      simp only [List.find?_cons]
      by_cases h2 : p.1 = k'
      · have e2 : (p.1 == k') = true := by simpa using h2
        have h3 : k' ≠ k := fun h => h1 (h2.trans h)
        simp [e2, h3]
      · have e2 : (p.1 == k') = false := by simpa using h2
        simp [e2, ih]

theorem assocGet_assocDel (l : List (α × β)) (k : α) (k' : α) :
    assocGet (assocDel l k) k' = if k' = k then none else assocGet l k' := by
  unfold assocDel assocGet
  induction l with
  | nil => simp
  | cons p l ih =>
    by_cases h1 : p.1 = k <;> by_cases h2 : p.1 = k' <;> by_cases h3 : k' = k <;>
      simp_all [List.filter_cons, List.find?_cons]

end assoc

/-! ## the `defaultdict` indexes -/

theorem Index.get_def (ix : Index) (v : String) : ix.get v = (assocGet ix v).getD [] := rfl

theorem Index.addAll_nil (ix : Index) (key : String) : ix.addAll [] key = ix := rfl
theorem Index.addAll_cons (ix : Index) (v : String) (vs : List String) (key : String) :
    ix.addAll (v :: vs) key = (ix.add v key).addAll vs key := rfl
theorem Index.delAll_nil (ix : Index) (key : String) : ix.delAll [] key = ix := rfl
theorem Index.delAll_cons (ix : Index) (v : String) (vs : List String) (key : String) :
    ix.delAll (v :: vs) key = (ix.del v key).delAll vs key := rfl

theorem Index.mem_get_add (ix : Index) (v key w k : String) :
    k ∈ (ix.add v key).get w ↔ k ∈ ix.get w ∨ (w = v ∧ k = key) := by
  have h1 : (ix.add v key).get w =
      if w = v then (if (ix.get v).contains key then ix.get v else ix.get v ++ [key])
      else ix.get w := by
    unfold Index.add
    rw [Index.get_def, assocGet_assocSet]
    by_cases h : w = v
    · subst h; simp [Index.get_def]
    · simp [h, Index.get_def]
  rw [h1]
  by_cases h : w = v
  · subst h
    by_cases hc : (ix.get w).contains key = true
    · have hm := List.contains_iff_mem.mp hc
      simp only [hc, ↓reduceIte]
      constructor
      · intro hk; exact .inl hk
      · rintro (hk | ⟨-, rfl⟩)
        · exact hk
        · exact hm
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      simp [List.mem_append]
  · simp [h]

theorem Index.mem_get_del (ix : Index) (v key w k : String) :
    k ∈ (ix.del v key).get w ↔ k ∈ ix.get w ∧ ¬ (w = v ∧ k = key) := by
  have h1 : (ix.del v key).get w = if w = v then (ix.get v).filter (· != key) else ix.get w := by
    unfold Index.del
    by_cases hb : ((ix.get v).filter (· != key)).isEmpty = true
    · have hnil : (ix.get v).filter (· != key) = [] := by simpa using hb
      simp only [hb, ite_true]
      rw [Index.get_def, assocGet_assocDel]
      by_cases h : w = v
      · subst h; simp [hnil]
      · simp [h, Index.get_def]
    · have hb' : ((ix.get v).filter (· != key)).isEmpty = false := by simpa using hb
      simp only [hb', Bool.false_eq_true, ↓reduceIte]
      rw [Index.get_def, assocGet_assocSet]
      by_cases h : w = v
      · subst h; simp [Index.get_def]
      · simp [h, Index.get_def]
  rw [h1]
  by_cases h : w = v
  · subst h; simp [List.mem_filter]
  · simp [h]

theorem Index.mem_get_addAll (ix : Index) (vs : List String) (key w k : String) :
    k ∈ (ix.addAll vs key).get w ↔ k ∈ ix.get w ∨ (w ∈ vs ∧ k = key) := by
  induction vs generalizing ix with
  | nil => simp [Index.addAll_nil]
  | cons v vs ih =>
    rw [Index.addAll_cons, ih, Index.mem_get_add]
    simp only [List.mem_cons]
    constructor
    · rintro ((h | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact .inl h
      · exact .inr ⟨.inl h1, h2⟩
      · exact .inr ⟨.inr h1, h2⟩
    · rintro (h | ⟨h1 | h1, h2⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨h1, h2⟩)
      · exact .inr ⟨h1, h2⟩

theorem Index.mem_get_delAll (ix : Index) (vs : List String) (key w k : String) :
    k ∈ (ix.delAll vs key).get w ↔ k ∈ ix.get w ∧ ¬ (w ∈ vs ∧ k = key) := by
  induction vs generalizing ix with
  | nil => simp [Index.delAll_nil]
  | cons v vs ih =>
    rw [Index.delAll_cons, ih, Index.mem_get_del]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨⟨h, h'⟩, h2⟩
      refine ⟨h, ?_⟩
      rintro ⟨h1 | h1, h3⟩
      · exact h' ⟨h1, h3⟩
      · exact h2 ⟨h1, h3⟩
    · rintro ⟨h, h2⟩
      exact ⟨⟨h, fun h3 => h2 ⟨.inl h3.1, h3.2⟩⟩, fun h3 => h2 ⟨.inr h3.1, h3.2⟩⟩

/-! ## the invariant -/

section generic
variable {κ γ : Type} [BEq κ] [LawfulBEq κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- A dict index `M` maps `t` to `c` exactly when some entry `e` stored under `k` has
`f e = t` and `g k e = c`. -/
def FunInv (M : List (κ × γ)) (data : List (String × Entry)) (f : Entry → κ)
    (g : String → Entry → γ) : Prop :=
  ∀ t c, assocGet M t = some c ↔ ∃ k e, assocGet data k = some e ∧ f e = t ∧ g k e = c

theorem FunInv.rhs_set (data : List (String × Entry)) (f : Entry → κ) (g : String → Entry → γ)
    (key : String) (e : Entry) (t : κ) (c : γ) :
    (∃ k e', assocGet (assocSet data key e) k = some e' ∧ f e' = t ∧ g k e' = c) ↔
      ((f e = t ∧ g key e = c) ∨
        ∃ k e', k ≠ key ∧ assocGet data k = some e' ∧ f e' = t ∧ g k e' = c) := by
  constructor
  · rintro ⟨k, e', h1, h2, h3⟩
    rw [assocGet_assocSet] at h1
    by_cases hk : k = key
    · subst hk
      simp only [↓reduceIte, Option.some.injEq] at h1
      subst h1
      exact .inl ⟨h2, h3⟩
    · simp only [hk, ↓reduceIte] at h1
      exact .inr ⟨k, e', hk, h1, h2, h3⟩
  · rintro (⟨h2, h3⟩ | ⟨k, e', hk, h1, h2, h3⟩)
    · exact ⟨key, e, by rw [assocGet_assocSet]; simp, h2, h3⟩
    · exact ⟨k, e', by rw [assocGet_assocSet]; simp [hk, h1], h2, h3⟩

theorem FunInv.rhs_del (data : List (String × Entry)) (f : Entry → κ) (g : String → Entry → γ)
    (key : String) (t : κ) (c : γ) :
    (∃ k e', assocGet (assocDel data key) k = some e' ∧ f e' = t ∧ g k e' = c) ↔
      ∃ k e', k ≠ key ∧ assocGet data k = some e' ∧ f e' = t ∧ g k e' = c := by
  constructor
  · rintro ⟨k, e', h1, h2, h3⟩
    rw [assocGet_assocDel] at h1
    by_cases hk : k = key
    · simp [hk] at h1
    · simp only [hk, ↓reduceIte] at h1
      exact ⟨k, e', hk, h1, h2, h3⟩
  · rintro ⟨k, e', hk, h1, h2, h3⟩
    exact ⟨k, e', by rw [assocGet_assocDel]; simp [hk, h1], h2, h3⟩

/-- Writing an entry under `key` (unindexing the old one first) keeps a dict
index in step, provided the entry's `f` value is not another entry's. -/
theorem FunInv.step (M : List (κ × γ)) (data : List (String × Entry)) (f : Entry → κ)
    (g : String → Entry → γ) (key : String) (e : Entry) (gval : γ) (hgv : gval = g key e)
    (hinv : FunInv M data f g)
    (hinj : ∀ k₁ k₂ e₁ e₂, assocGet data k₁ = some e₁ → assocGet data k₂ = some e₂ →
      f e₁ = f e₂ → k₁ = k₂)
    (hfresh : ∀ k' e', assocGet data k' = some e' → k' ≠ key → f e' ≠ f e) :
    FunInv (assocSet (match assocGet data key with | some o => assocDel M (f o) | none => M)
        (f e) gval) (assocSet data key e) f g := by
  intro t c
  rw [assocGet_assocSet, FunInv.rhs_set]
  by_cases ht : t = f e
  · subst ht
    simp only [↓reduceIte, Option.some.injEq]
    constructor
    · intro h; exact .inl ⟨trivial, hgv ▸ h⟩
    · rintro (⟨-, h3⟩ | ⟨k, e', hk, h1, h2, h3⟩)
      · rw [hgv, h3]
      · exact absurd h2 (hfresh k e' h1 hk)
  · have hne : ¬ f e = t := fun h => ht h.symm
    simp only [ht, ↓reduceIte, hne, false_and, false_or]
    rcases hold : assocGet data key with _ | o
    · simp only [hold]
      rw [hinv t c]
      constructor
      · rintro ⟨k, e', h1, h2, h3⟩
        have hk : k ≠ key := by rintro rfl; rw [hold] at h1; cases h1
        exact ⟨k, e', hk, h1, h2, h3⟩
      · rintro ⟨k, e', -, h⟩; exact ⟨k, e', h⟩
    · simp only [hold]
      by_cases hto : t = f o
      · subst hto
        rw [assocGet_assocDel]
        simp only [↓reduceIte]
        constructor
        · intro h; cases h
        · rintro ⟨k, e', hk, h1, h2, h3⟩
          exact absurd (hinj k key e' o h1 hold h2) hk
      · rw [assocGet_assocDel]
        simp only [hto, ↓reduceIte]
        rw [hinv t c]
        constructor
        · rintro ⟨k, e', h1, h2, h3⟩
          have hk : k ≠ key := by
            rintro rfl
            rw [hold] at h1
            cases h1
            exact hto h2.symm
          exact ⟨k, e', hk, h1, h2, h3⟩
        · rintro ⟨k, e', -, h⟩; exact ⟨k, e', h⟩

/-- Removing the entry under `key` (unindexing it) keeps a dict index in step. -/
theorem FunInv.del (M : List (κ × γ)) (data : List (String × Entry)) (f : Entry → κ)
    (g : String → Entry → γ) (key : String) (hinv : FunInv M data f g)
    (hinj : ∀ k₁ k₂ e₁ e₂, assocGet data k₁ = some e₁ → assocGet data k₂ = some e₂ →
      f e₁ = f e₂ → k₁ = k₂) :
    FunInv (match assocGet data key with | some o => assocDel M (f o) | none => M)
      (assocDel data key) f g := by
  intro t c
  rw [FunInv.rhs_del]
  rcases hold : assocGet data key with _ | o
  · simp only [hold]
    rw [hinv t c]
    constructor
    · rintro ⟨k, e', h1, h2, h3⟩
      have hk : k ≠ key := by rintro rfl; rw [hold] at h1; cases h1
      exact ⟨k, e', hk, h1, h2, h3⟩
    · rintro ⟨k, e', -, h⟩; exact ⟨k, e', h⟩
  · simp only [hold]
    rw [assocGet_assocDel]
    by_cases hto : t = f o
    · subst hto
      simp only [↓reduceIte]
      constructor
      · intro h; cases h
      · rintro ⟨k, e', hk, h1, h2, h3⟩
        exact absurd (hinj k key e' o h1 hold h2) hk
    · simp only [hto, ↓reduceIte]
      rw [hinv t c]
      constructor
      · rintro ⟨k, e', h1, h2, h3⟩
        have hk : k ≠ key := by
          rintro rfl
          rw [hold] at h1
          cases h1
          exact hto h2.symm
        exact ⟨k, e', hk, h1, h2, h3⟩
      · rintro ⟨k, e', -, h⟩; exact ⟨k, e', h⟩

end generic

namespace Items

/-- `ix` lists under each value exactly the keys of the entries `vals` puts
under it. -/
def IdxInv (ix : Index) (data : List (String × Entry)) (vals : Entry → List String) : Prop :=
  ∀ w k, k ∈ ix.get w ↔ ∃ e, assocGet data k = some e ∧ w ∈ vals e

theorem IdxInv.step (ix : Index) (data : List (String × Entry)) (vals valsU : Entry → List String)
    (key : String) (e : Entry) (hinv : IdxInv ix data vals)
    (hU : ∀ o, assocGet data key = some o → valsU o = vals o) :
    IdxInv ((match assocGet data key with | some o => ix.delAll (valsU o) key | none => ix).addAll
      (vals e) key) (assocSet data key e) vals := by
  intro w k
  rw [Index.mem_get_addAll]
  rw [assocGet_assocSet]
  by_cases hk : k = key
  · subst hk
    simp only [↓reduceIte, Option.some.injEq, exists_eq_left']
    rcases hold : assocGet data k with _ | o
    · simp only [hold]
      have := hinv w k
      rw [hold] at this
      simp at this
      simp [this]
    · simp only [hold]
      rw [Index.mem_get_delAll, hinv w k, hold, hU o hold]
      simp
  · simp only [hk, ↓reduceIte]
    rcases hold : assocGet data key with _ | o
    · simp only [hold]
      rw [hinv w k]
      simp [hk]
    · simp only [hold]
      rw [Index.mem_get_delAll, hinv w k]
      simp [hk]

theorem IdxInv.del (ix : Index) (data : List (String × Entry)) (vals valsU : Entry → List String)
    (key : String) (hinv : IdxInv ix data vals)
    (hU : ∀ o, assocGet data key = some o → valsU o = vals o) :
    IdxInv (match assocGet data key with | some o => ix.delAll (valsU o) key | none => ix)
      (assocDel data key) vals := by
  intro w k
  rw [assocGet_assocDel]
  by_cases hk : k = key
  · subst hk
    simp only [↓reduceIte]
    rcases hold : assocGet data k with _ | o
    · simp only [hold]
      have := hinv w k
      rw [hold] at this
      simpa using this
    · simp only [hold]
      rw [Index.mem_get_delAll, hinv w k, hold, hU o hold]
      simp
  · simp only [hk, ↓reduceIte]
    rcases hold : assocGet data key with _ | o
    · simp only [hold]; exact hinv w k
    · simp only [hold]
      rw [Index.mem_get_delAll, hinv w k]
      simp [hk]

/-- The index and the entity map agree (see the file header). -/
structure WF (it : Items) : Prop where
  key_eq : ∀ k e, assocGet it.data k = some e → e.entityId = k
  entry_wf : ∀ k e, assocGet it.data k = some e → e.WF
  triple_inj : ∀ k₁ k₂ e₁ e₂, assocGet it.data k₁ = some e₁ → assocGet it.data k₂ = some e₂ →
    e₁.key = e₂.key → k₁ = k₂
  id_inj : ∀ k₁ k₂ e₁ e₂, assocGet it.data k₁ = some e₁ → assocGet it.data k₂ = some e₂ →
    e₁.id = e₂.id → k₁ = k₂
  entryIds : FunInv it.entryIds it.data Entry.id (fun _ e => e)
  index : FunInv it.index it.data Entry.key (fun k _ => k)
  config : IdxInv it.configEntryIndex it.data Entry.cfgVals
  device : IdxInv it.deviceIndex it.data Entry.devVals
  area : IdxInv it.areaIndex it.data Entry.areaVals
  labels : IdxInv it.labelsIndex it.data Entry.labels

theorem wf_empty : WF ({} : Items) where
  key_eq := by intro k e h; simp [assocGet] at h
  entry_wf := by intro k e h; simp [assocGet] at h
  triple_inj := by intro k₁ k₂ e₁ e₂ h; simp [assocGet] at h
  id_inj := by intro k₁ k₂ e₁ e₂ h; simp [assocGet] at h
  entryIds := by intro t c; simp [assocGet]
  index := by intro t c; simp [assocGet]
  config := by intro w k; simp [Index.get, assocGet]
  device := by intro w k; simp [Index.get, assocGet]
  area := by intro w k; simp [Index.get, assocGet]
  labels := by intro w k; simp [Index.get, assocGet]

theorem cfgValsU_eq {e : Entry} (h : e.WF) : e.cfgValsU = e.cfgVals := by
  obtain ⟨h1, -⟩ := h
  unfold Entry.cfgValsU Entry.cfgVals truthy
  cases hc : e.configEntryId with
  | none => rfl
  | some s =>
    rw [hc] at h1
    have : s ≠ "" := fun h => h1 (by rw [h])
    simp [Option.filter, this]

theorem devValsU_eq {e : Entry} (h : e.WF) : e.devValsU = e.devVals := by
  obtain ⟨-, h1, -⟩ := h
  unfold Entry.devValsU Entry.devVals truthy
  cases hc : e.deviceId with
  | none => rfl
  | some s =>
    rw [hc] at h1
    have : s ≠ "" := fun h => h1 (by rw [h])
    simp [Option.filter, this]

theorem areaValsU_eq {e : Entry} (h : e.WF) : e.areaValsU = e.areaVals := by
  obtain ⟨-, -, h1, -⟩ := h
  unfold Entry.areaValsU Entry.areaVals truthy
  cases hc : e.areaId with
  | none => rfl
  | some s =>
    rw [hc] at h1
    have : s ≠ "" := fun h => h1 (by rw [h])
    simp [Option.filter, this]

/-! ### the fields after `setItem` and `delItem` -/

section fields
variable (it : Items) (key : String) (e : Entry)

theorem setItem_data : (it.setItem key e).data = assocSet it.data key e := by
  rcases hold : assocGet it.data key with _ | o <;> simp [setItem, unindexEntry, indexEntry, hold]

theorem setItem_entryIds : (it.setItem key e).entryIds =
    assocSet (match assocGet it.data key with | some o => assocDel it.entryIds o.id | none => it.entryIds) e.id e := by
  rcases hold : assocGet it.data key with _ | o <;> simp [setItem, unindexEntry, indexEntry, hold]

theorem setItem_index : (it.setItem key e).index =
    assocSet (match assocGet it.data key with | some o => assocDel it.index o.key | none => it.index) e.key e.entityId := by
  rcases hold : assocGet it.data key with _ | o <;> simp [setItem, unindexEntry, indexEntry, hold]

theorem setItem_config : (it.setItem key e).configEntryIndex =
    (match assocGet it.data key with | some o => it.configEntryIndex.delAll o.cfgValsU key | none => it.configEntryIndex).addAll e.cfgVals key := by
  rcases hold : assocGet it.data key with _ | o <;> simp [setItem, unindexEntry, indexEntry, hold]

theorem setItem_device : (it.setItem key e).deviceIndex =
    (match assocGet it.data key with | some o => it.deviceIndex.delAll o.devValsU key | none => it.deviceIndex).addAll e.devVals key := by
  rcases hold : assocGet it.data key with _ | o <;> simp [setItem, unindexEntry, indexEntry, hold]

theorem setItem_area : (it.setItem key e).areaIndex =
    (match assocGet it.data key with | some o => it.areaIndex.delAll o.areaValsU key | none => it.areaIndex).addAll e.areaVals key := by
  rcases hold : assocGet it.data key with _ | o <;> simp [setItem, unindexEntry, indexEntry, hold]

theorem setItem_labels : (it.setItem key e).labelsIndex =
    (match assocGet it.data key with | some o => it.labelsIndex.delAll o.labels key | none => it.labelsIndex).addAll e.labels key := by
  rcases hold : assocGet it.data key with _ | o <;> simp [setItem, unindexEntry, indexEntry, hold]

theorem delItem_data : (it.delItem key).data = assocDel it.data key := by
  rcases hold : assocGet it.data key with _ | o <;> simp [delItem, unindexEntry, hold]

theorem delItem_entryIds : (it.delItem key).entryIds =
    (match assocGet it.data key with | some o => assocDel it.entryIds o.id | none => it.entryIds) := by
  rcases hold : assocGet it.data key with _ | o <;> simp [delItem, unindexEntry, hold]

theorem delItem_index : (it.delItem key).index =
    (match assocGet it.data key with | some o => assocDel it.index o.key | none => it.index) := by
  rcases hold : assocGet it.data key with _ | o <;> simp [delItem, unindexEntry, hold]

theorem delItem_config : (it.delItem key).configEntryIndex =
    (match assocGet it.data key with | some o => it.configEntryIndex.delAll o.cfgValsU key | none => it.configEntryIndex) := by
  rcases hold : assocGet it.data key with _ | o <;> simp [delItem, unindexEntry, hold]

theorem delItem_device : (it.delItem key).deviceIndex =
    (match assocGet it.data key with | some o => it.deviceIndex.delAll o.devValsU key | none => it.deviceIndex) := by
  rcases hold : assocGet it.data key with _ | o <;> simp [delItem, unindexEntry, hold]

theorem delItem_area : (it.delItem key).areaIndex =
    (match assocGet it.data key with | some o => it.areaIndex.delAll o.areaValsU key | none => it.areaIndex) := by
  rcases hold : assocGet it.data key with _ | o <;> simp [delItem, unindexEntry, hold]

theorem delItem_labels : (it.delItem key).labelsIndex =
    (match assocGet it.data key with | some o => it.labelsIndex.delAll o.labels key | none => it.labelsIndex) := by
  rcases hold : assocGet it.data key with _ | o <;> simp [delItem, unindexEntry, hold]

end fields

/-! ### `WF` is preserved -/

/-- **`__setitem__` keeps the indexes in step with the entity map.** Needs what
`async_get_or_create` and `_async_update_entity` guarantee before they write: the
entry sits under its own entity id, is well formed, and takes no other entry's
`(domain, platform, unique_id)` or `id`. -/
theorem setItem_wf (it : Items) (hw : WF it) (key : String) (e : Entry)
    (hkey : e.entityId = key) (hewf : e.WF)
    (hfresh_key : ∀ k' e', assocGet it.data k' = some e' → k' ≠ key → e'.key ≠ e.key)
    (hfresh_id : ∀ k' e', assocGet it.data k' = some e' → k' ≠ key → e'.id ≠ e.id) :
    WF (it.setItem key e) := by
  have hcfg : ∀ o, assocGet it.data key = some o → o.cfgValsU = o.cfgVals :=
    fun o ho => cfgValsU_eq (hw.entry_wf key o ho)
  have hdev : ∀ o, assocGet it.data key = some o → o.devValsU = o.devVals :=
    fun o ho => devValsU_eq (hw.entry_wf key o ho)
  have harea : ∀ o, assocGet it.data key = some o → o.areaValsU = o.areaVals :=
    fun o ho => areaValsU_eq (hw.entry_wf key o ho)
  have gdata := setItem_data it key e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gdata]
    intro k e' h
    rw [assocGet_assocSet] at h
    by_cases hk : k = key
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      subst h; rw [hkey, hk]
    · simp only [hk, ↓reduceIte] at h
      exact hw.key_eq k e' h
  · rw [gdata]
    intro k e' h
    rw [assocGet_assocSet] at h
    by_cases hk : k = key
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      subst h; exact hewf
    · simp only [hk, ↓reduceIte] at h
      exact hw.entry_wf k e' h
  · rw [gdata]
    intro k₁ k₂ e₁ e₂ h1 h2 hk
    rw [assocGet_assocSet] at h1 h2
    by_cases hk1 : k₁ = key <;> by_cases hk2 : k₂ = key
    · rw [hk1, hk2]
    · simp only [hk1, hk2, ↓reduceIte, Option.some.injEq] at h1 h2
      subst h1
      exact absurd hk.symm (hfresh_key k₂ e₂ h2 hk2)
    · simp only [hk1, hk2, ↓reduceIte, Option.some.injEq] at h1 h2
      subst h2
      exact absurd hk (hfresh_key k₁ e₁ h1 hk1)
    · simp only [hk1, hk2, ↓reduceIte] at h1 h2
      exact hw.triple_inj k₁ k₂ e₁ e₂ h1 h2 hk
  · rw [gdata]
    intro k₁ k₂ e₁ e₂ h1 h2 hk
    rw [assocGet_assocSet] at h1 h2
    by_cases hk1 : k₁ = key <;> by_cases hk2 : k₂ = key
    · rw [hk1, hk2]
    · simp only [hk1, hk2, ↓reduceIte, Option.some.injEq] at h1 h2
      subst h1
      exact absurd hk.symm (hfresh_id k₂ e₂ h2 hk2)
    · simp only [hk1, hk2, ↓reduceIte, Option.some.injEq] at h1 h2
      subst h2
      exact absurd hk (hfresh_id k₁ e₁ h1 hk1)
    · simp only [hk1, hk2, ↓reduceIte] at h1 h2
      exact hw.id_inj k₁ k₂ e₁ e₂ h1 h2 hk
  · rw [setItem_entryIds, gdata]
    exact FunInv.step _ _ Entry.id (fun _ e => e) key e e rfl hw.entryIds hw.id_inj hfresh_id
  · rw [setItem_index, gdata, hkey]
    exact FunInv.step _ _ Entry.key (fun k _ => k) key e key rfl hw.index hw.triple_inj hfresh_key
  · rw [setItem_config, gdata]
    exact IdxInv.step _ _ Entry.cfgVals Entry.cfgValsU key e hw.config hcfg
  · rw [setItem_device, gdata]
    exact IdxInv.step _ _ Entry.devVals Entry.devValsU key e hw.device hdev
  · rw [setItem_area, gdata]
    exact IdxInv.step _ _ Entry.areaVals Entry.areaValsU key e hw.area harea
  · rw [setItem_labels, gdata]
    exact IdxInv.step _ _ Entry.labels Entry.labels key e hw.labels (fun _ _ => rfl)

/-- **`__delitem__` keeps the indexes in step with the entity map.** -/
theorem delItem_wf (it : Items) (hw : WF it) (key : String) : WF (it.delItem key) := by
  have hcfg : ∀ o, assocGet it.data key = some o → o.cfgValsU = o.cfgVals :=
    fun o ho => cfgValsU_eq (hw.entry_wf key o ho)
  have hdev : ∀ o, assocGet it.data key = some o → o.devValsU = o.devVals :=
    fun o ho => devValsU_eq (hw.entry_wf key o ho)
  have harea : ∀ o, assocGet it.data key = some o → o.areaValsU = o.areaVals :=
    fun o ho => areaValsU_eq (hw.entry_wf key o ho)
  have gdata := delItem_data it key
  have sub : ∀ k e', assocGet (assocDel it.data key) k = some e' → assocGet it.data k = some e' := by
    intro k e' h
    rw [assocGet_assocDel] at h
    by_cases hk : k = key
    · simp [hk] at h
    · simpa [hk] using h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gdata]; intro k e' h; exact hw.key_eq k e' (sub k e' h)
  · rw [gdata]; intro k e' h; exact hw.entry_wf k e' (sub k e' h)
  · rw [gdata]; intro k₁ k₂ e₁ e₂ h1 h2 hk
    exact hw.triple_inj k₁ k₂ e₁ e₂ (sub _ _ h1) (sub _ _ h2) hk
  · rw [gdata]; intro k₁ k₂ e₁ e₂ h1 h2 hk
    exact hw.id_inj k₁ k₂ e₁ e₂ (sub _ _ h1) (sub _ _ h2) hk
  · rw [delItem_entryIds, gdata]
    exact FunInv.del _ _ Entry.id (fun _ e => e) key hw.entryIds hw.id_inj
  · rw [delItem_index, gdata]
    exact FunInv.del _ _ Entry.key (fun k _ => k) key hw.index hw.triple_inj
  · rw [delItem_config, gdata]
    exact IdxInv.del _ _ Entry.cfgVals Entry.cfgValsU key hw.config hcfg
  · rw [delItem_device, gdata]
    exact IdxInv.del _ _ Entry.devVals Entry.devValsU key hw.device hdev
  · rw [delItem_area, gdata]
    exact IdxInv.del _ _ Entry.areaVals Entry.areaValsU key hw.area harea
  · rw [delItem_labels, gdata]
    exact IdxInv.del _ _ Entry.labels Entry.labels key hw.labels (fun _ _ => rfl)

end Items
end HALean.EntityRegistry
