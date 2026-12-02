/-
  Lemmas about the two-level indices of `registry.py`
  (`defaultdict(dict)`: value -> keys): `_index_entry`'s additions and
  `_unindex_entry_value`'s removals, including over the `{... for ...}` sets
  the area and floor registries loop over (`dedup`).
-/
import HALean.Registry.NameRegistryProofs

namespace HALean.Registry

/-! ## `dedup` -/

theorem mem_dedup (l : List String) (x : String) : x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a t ih =>
    unfold dedup
    by_cases h : t.contains a = true
    · simp only [h, ite_true]
      rw [ih]
      have : a ∈ t := by simpa using h
      constructor
      · intro hx; exact List.mem_cons_of_mem _ hx
      · intro hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact this
        · exact hx
    · simp only [h, if_false]
      simp [ih]

theorem nodup_dedup (l : List String) : (dedup l).Nodup := by
  induction l with
  | nil => simp [dedup]
  | cons a t ih =>
    unfold dedup
    by_cases h : t.contains a = true
    · simp only [h, ite_true]; exact ih
    · simp only [h, if_false]
      refine List.nodup_cons.2 ⟨?_, ih⟩
      rw [mem_dedup]
      simpa using h

/-! ## Two-level indices -/

/-- `key` is listed under `value` in the index. -/
def idxMem (idx : PyDict (PyDict Bool)) (v k : String) : Prop :=
  ∃ inner, idx.get? v = some inner ∧ inner.contains k = true

theorem indexEntryValue_mem (key value : String) (idx : PyDict (PyDict Bool)) (v k : String) :
    idxMem (indexEntryValue key value idx) v k ↔ (v = value ∧ k = key) ∨ idxMem idx v k := by
  unfold idxMem indexEntryValue
  rw [PyDict.get?_set]
  by_cases hv : v = value
  · subst hv
    cases hg : idx.get? v with
    | none => simp [PyDict.contains, PyDict.get?_set, PyDict.get?]
    | some inner => simp [PyDict.contains_set, hg]
  · simp [hv]

theorem foldl_index_mem (key : String) (vs : List String) :
    ∀ (idx : PyDict (PyDict Bool)) (v k : String),
    idxMem (List.foldl (fun idx a => indexEntryValue key a idx) idx vs) v k ↔
      (k = key ∧ v ∈ vs) ∨ idxMem idx v k := by
  induction vs with
  | nil => intro idx v k; simp
  | cons a t ih =>
    intro idx v k
    simp only [List.foldl_cons, ih, indexEntryValue_mem, List.mem_cons]
    constructor
    · rintro (⟨h1, h2⟩ | (⟨h1, h2⟩ | h))
      · exact Or.inl ⟨h1, Or.inr h2⟩
      · exact Or.inl ⟨h2, Or.inl h1⟩
      · exact Or.inr h
    · rintro (⟨h1, h2 | h2⟩ | h)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr h)

theorem unindexEntryValue_ok (key value : String) (idx : PyDict (PyDict Bool))
    (h : idxMem idx value key) :
    ∃ idx', unindexEntryValue key value idx = .ok idx' ∧
      ∀ v k, idxMem idx' v k ↔ idxMem idx v k ∧ ¬(v = value ∧ k = key) := by
  obtain ⟨inner, hg, hc⟩ := h
  have hd : inner.del key = some (inner.filter (fun p => p.1 != key)) := by
    simp [PyDict.del, hc]
  have hf : ∀ k, PyDict.get? (inner.filter (fun p => p.1 != key)) k =
      if k = key then none else inner.get? k := fun k => PyDict.get?_filter _ _ _
  by_cases he : (inner.filter (fun p => p.1 != key)).isEmpty = true
  · have hnil : inner.filter (fun p => p.1 != key) = [] := by simpa using he
    have hdi : idx.del value = some (idx.filter (fun p => p.1 != value)) := by
      simp [PyDict.del, PyDict.contains, hg]
    refine ⟨idx.filter (fun p => p.1 != value), ?_, ?_⟩
    · simp [unindexEntryValue, hg, hd, he, hdi]
      try rfl
    · intro v k
      unfold idxMem
      rw [PyDict.get?_filter]
      by_cases hv : v = value
      · subst hv
        simp only [ite_true]
        constructor
        · rintro ⟨_, h, _⟩; cases h
        · rintro ⟨⟨inner', hg', hc'⟩, hk⟩
          exfalso
          rw [hg] at hg'; cases hg'
          have hk' : ¬ k = key := fun h' => hk (by simp [h'])
          have := hf k
          rw [hnil] at this
          simp [PyDict.get?, hk'] at this
          have h3 : inner.contains k = false := by simp [PyDict.contains, ← this]
          rw [h3] at hc'; cases hc'
      · simp [hv]
  · refine ⟨idx.set value (inner.filter (fun p => p.1 != key)), ?_, ?_⟩
    · simp [unindexEntryValue, hg, hd, he]
      try rfl
    · intro v k
      unfold idxMem
      rw [PyDict.get?_set]
      by_cases hv : v = value
      · subst hv
        simp only [ite_true]
        constructor
        · rintro ⟨inner', hg', hc'⟩
          cases hg'
          have hk : ¬ k = key := by
            rintro rfl
            simp [PyDict.contains, hf] at hc'
          refine ⟨⟨inner, hg, ?_⟩, by simp [hk]⟩
          simp [PyDict.contains, hf, hk] at hc' ⊢
          exact hc'
        · rintro ⟨⟨inner', hg', hc'⟩, hk⟩
          rw [hg] at hg'; cases hg'
          have hk' : ¬ k = key := fun h' => hk (by simp [h'])
          refine ⟨_, rfl, ?_⟩
          simp [PyDict.contains, hf, hk']
          simpa [PyDict.contains] using hc'
      · simp [hv]

theorem unindexEntryValue_missing (key value : String) (idx : PyDict (PyDict Bool))
    (h : ¬ idxMem idx value key) :
    unindexEntryValue key value idx = .error (.keyError key) := by
  unfold unindexEntryValue
  cases hg : idx.get? value with
  | none => rfl
  | some inner =>
    have : inner.contains key = false := by
      cases hc : inner.contains key
      · rfl
      · exact absurd ⟨inner, hg, hc⟩ h
    have hd : inner.del key = none := by simp [PyDict.del, this]
    simp [hd]
    rfl

theorem foldlM_unindex_ok (key : String) :
    ∀ (vs : List String) (idx : PyDict (PyDict Bool)), vs.Nodup →
    (∀ v ∈ vs, idxMem idx v key) →
    ∃ idx', List.foldlM (fun idx a => unindexEntryValue key a idx) idx vs = .ok idx' ∧
      ∀ v k, idxMem idx' v k ↔ idxMem idx v k ∧ ¬(k = key ∧ v ∈ vs) := by
  intro vs
  induction vs with
  | nil => intro idx _ _; exact ⟨idx, rfl, by simp⟩
  | cons a t ih =>
    intro idx hnd hall
    obtain ⟨idx1, h1, hm1⟩ := unindexEntryValue_ok key a idx (hall a (List.mem_cons_self ..))
    have hnd' := List.nodup_cons.1 hnd
    obtain ⟨idx', h2, hm2⟩ := ih idx1 hnd'.2 (by
      intro v hv
      rw [hm1]
      refine ⟨hall v (List.mem_cons_of_mem _ hv), ?_⟩
      rintro ⟨rfl, _⟩
      exact hnd'.1 hv)
    refine ⟨idx', ?_, ?_⟩
    · simp only [List.foldlM_cons, h1]
      exact h2
    · intro v k
      rw [hm2, hm1]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨⟨h, hn1⟩, hn2⟩
        exact ⟨h, fun ⟨hk, hv⟩ => hv.elim (fun e => hn1 ⟨e, hk⟩) (fun e => hn2 ⟨hk, e⟩)⟩
      · rintro ⟨h, hn⟩
        exact ⟨⟨h, fun ⟨e, hk⟩ => hn ⟨hk, Or.inl e⟩⟩, fun ⟨hk, e⟩ => hn ⟨hk, Or.inr e⟩⟩

/-! ## An index that mirrors the data -/

/-- The index lists key `k` under value `v` exactly when the entry stored at
`k` has `v` among the values `proj` gives it (`proj` is the list of values
the entry is indexed by, e.g. its normalized aliases). -/
def IdxInv {E : Type} (idx : PyDict (PyDict Bool)) (data : PyDict E) (proj : E → List String) : Prop :=
  ∀ v k, idxMem idx v k ↔ ∃ e, data.get? k = some e ∧ v ∈ proj e

theorem idxInv_empty {E : Type} (proj : E → List String) : IdxInv [] ([] : PyDict E) proj := by
  intro v k
  simp [idxMem, PyDict.get?]

/-- `_index_entry` of a new key. -/
theorem idxInv_add {E : Type} (idx : PyDict (PyDict Bool)) (data : PyDict E) (proj : E → List String)
    (key : String) (e : E) (h : IdxInv idx data proj) (hk : data.get? key = none) :
    IdxInv (List.foldl (fun idx a => indexEntryValue key a idx) idx (dedup (proj e)))
      (data.set key e) proj := by
  intro v k
  rw [foldl_index_mem, mem_dedup, h v k, PyDict.get?_set]
  by_cases hk' : k = key
  · subst hk'
    constructor
    · rintro (⟨_, h2⟩ | ⟨e', h1, _⟩)
      · exact ⟨e, by simp, h2⟩
      · rw [hk] at h1; cases h1
    · rintro ⟨e', h1, h2⟩
      simp at h1; subst h1; exact Or.inl ⟨rfl, h2⟩
  · simp [hk']

/-- `_unindex_entry` of a stored key (the values of the old entry are removed). -/
theorem idxInv_remove {E : Type} (idx : PyDict (PyDict Bool)) (data : PyDict E) (proj : E → List String)
    (key : String) (old : E) (h : IdxInv idx data proj) (hk : data.get? key = some old) :
    ∃ idx1, List.foldlM (fun idx a => unindexEntryValue key a idx) idx (dedup (proj old)) = .ok idx1 ∧
      ∀ v k, idxMem idx1 v k ↔ idxMem idx v k ∧ ¬(k = key ∧ v ∈ proj old) := by
  obtain ⟨idx1, h1, h2⟩ := foldlM_unindex_ok key (dedup (proj old)) idx (nodup_dedup _) (by
    intro v hv
    rw [mem_dedup] at hv
    exact (h v key).2 ⟨old, hk, hv⟩)
  exact ⟨idx1, h1, by simpa [mem_dedup] using h2⟩

/-- After removing the old entry's values and adding the new entry's, the
index mirrors the data with the key's entry replaced. -/
theorem idxInv_replace {E : Type} (idx idx1 : PyDict (PyDict Bool)) (data : PyDict E)
    (proj : E → List String) (key : String) (old e : E) (h : IdxInv idx data proj)
    (hk : data.get? key = some old)
    (h1 : ∀ v k, idxMem idx1 v k ↔ idxMem idx v k ∧ ¬(k = key ∧ v ∈ proj old)) :
    IdxInv (List.foldl (fun idx a => indexEntryValue key a idx) idx1 (dedup (proj e)))
      (data.set key e) proj := by
  intro v k
  rw [foldl_index_mem, mem_dedup, h1, h v k, PyDict.get?_set]
  by_cases hk' : k = key
  · subst hk'
    constructor
    · rintro (⟨_, h2⟩ | ⟨⟨e', h3, h4⟩, h5⟩)
      · exact ⟨e, by simp, h2⟩
      · exact absurd ⟨rfl, by rw [hk] at h3; cases h3; exact h4⟩ h5
    · rintro ⟨e', h3, h4⟩
      simp at h3; subst h3; exact Or.inl ⟨rfl, h4⟩
  · constructor
    · rintro (⟨h2, _⟩ | ⟨⟨e', h3, h4⟩, _⟩)
      · exact absurd h2 hk'
      · exact ⟨e', by simp [hk', h3], h4⟩
    · rintro ⟨e', h3, h4⟩
      simp [hk'] at h3
      exact Or.inr ⟨⟨e', h3, h4⟩, fun ⟨h5, _⟩ => hk' h5⟩

/-- Deleting a stored key: afterwards the index mirrors the smaller data. -/
theorem idxInv_del {E : Type} (idx idx1 : PyDict (PyDict Bool)) (data : PyDict E)
    (proj : E → List String) (key : String) (old : E) (h : IdxInv idx data proj)
    (hk : data.get? key = some old)
    (h1 : ∀ v k, idxMem idx1 v k ↔ idxMem idx v k ∧ ¬(k = key ∧ v ∈ proj old)) :
    IdxInv idx1 (data.filter (fun p => p.1 != key)) proj := by
  intro v k
  rw [h1, h v k, PyDict.get?_filter]
  by_cases hk' : k = key
  · subst hk'
    simp
    intro e' h3 h4
    rw [hk] at h3; cases h3; exact h4
  · simp [hk']

theorem mem_keys_iff {α : Type} (d : PyDict α) (k : String) :
    k ∈ d.keys ↔ d.contains k = true := by
  induction d with
  | nil => simp [PyDict.keys, PyDict.contains, PyDict.get?]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    simp only [PyDict.keys, List.map_cons, List.mem_cons] at ih ⊢
    simp only [PyDict.contains, PyDict.get?_cons] at ih ⊢
    by_cases h : a = k
    · simp [h]
    · simp [h, Ne.symm h, ih]

theorem mapM_lookup_ok {E : Type} (data : PyDict E) :
    ∀ (ks : List String), (∀ k ∈ ks, ∃ e, data.get? k = some e) →
    ∃ L, ks.mapM (fun k =>
        match data.get? k with
        | some e => (pure e : Except RegError E)
        | none => throw (RegError.keyError k)) = .ok L ∧
      ∀ x, x ∈ L ↔ ∃ k ∈ ks, data.get? k = some x := by
  intro ks
  induction ks with
  | nil => intro _; exact ⟨[], rfl, by simp⟩
  | cons a t ih =>
    intro h
    obtain ⟨e, he⟩ := h a (List.mem_cons_self ..)
    obtain ⟨L, hL, hx⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    refine ⟨e :: L, ?_, ?_⟩
    · simp only [List.mapM_cons, he, hL]
      rfl
    · intro x
      simp only [List.mem_cons, hx, he]
      constructor
      · rintro (rfl | ⟨k, hk, h2⟩)
        · exact ⟨a, Or.inl rfl, by simp [he]⟩
        · exact ⟨k, Or.inr hk, h2⟩
      · rintro ⟨k, hk | hk, h2⟩
        · subst hk; rw [he] at h2; cases h2; exact Or.inl rfl
        · exact Or.inr ⟨k, hk, h2⟩

/-- `[data[key] for key in index.get(value, ())]` when every key the index
lists under `value` is stored: it succeeds, and gives exactly the stored
entries of those keys. -/
theorem entriesOfIndex_ok {E : Type} (data : PyDict E) (index : PyDict (PyDict Bool)) (value : String)
    (h : ∀ k, idxMem index value k → ∃ e, data.get? k = some e) :
    ∃ L, ((index.get? value).getD []).keys.mapM (fun k =>
        match data.get? k with
        | some e => (pure e : Except RegError E)
        | none => throw (RegError.keyError k)) = .ok L ∧
      ∀ x, x ∈ L ↔ ∃ k, idxMem index value k ∧ data.get? k = some x := by
  have hall : ∀ k ∈ ((index.get? value).getD []).keys, ∃ e, data.get? k = some e := by
    intro k hk
    rw [mem_keys_iff] at hk
    apply h
    cases hg : index.get? value with
    | none => simp [hg, PyDict.contains, PyDict.get?] at hk
    | some inner => simp only [hg, Option.getD_some] at hk; exact ⟨inner, hg, hk⟩
  obtain ⟨L, hL, hx⟩ := mapM_lookup_ok data _ hall
  refine ⟨L, hL, ?_⟩
  intro x
  rw [hx]
  constructor
  · rintro ⟨k, hk, h2⟩
    rw [mem_keys_iff] at hk
    refine ⟨k, ?_, h2⟩
    cases hg : index.get? value with
    | none => simp [hg, PyDict.contains, PyDict.get?] at hk
    | some inner => simp only [hg, Option.getD_some] at hk; exact ⟨inner, hg, hk⟩
  · rintro ⟨k, ⟨inner, hg, hc⟩, h2⟩
    refine ⟨k, ?_, h2⟩
    rw [mem_keys_iff]
    simp [hg, hc]

/-! ## `async_reorder` -/

theorem keys_set_new {α : Type} (d : PyDict α) (k : String) (v : α) (h : k ∉ d.keys) :
    (d.set k v).keys = d.keys ++ [k] := by
  induction d with
  | nil => simp [PyDict.set, PyDict.keys]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    simp only [PyDict.keys, List.map_cons, List.mem_cons, not_or] at h ih ⊢
    simp only [PyDict.set]
    have hne : a ≠ k := fun e => h.1 e.symm
    simp [hne]
    exact ih h.2

theorem reorder_foldlM {E : Type} (data : PyDict E) :
    ∀ (ids : List String) (acc : PyDict E),
    (∀ id ∈ ids, ∃ v, data.get? id = some v) →
    ∃ d', ids.foldlM (fun d id =>
        match data.get? id with
        | some v => (pure (d.set id v) : Except RegError (PyDict E))
        | none => throw (RegError.keyError id)) acc = .ok d' ∧
      (∀ k, d'.get? k = if k ∈ ids then data.get? k else acc.get? k) ∧
      (ids.Nodup → (∀ id ∈ ids, id ∉ acc.keys) → d'.keys = acc.keys ++ ids) := by
  intro ids
  induction ids with
  | nil => intro acc _; exact ⟨acc, rfl, by simp, by simp⟩
  | cons a t ih =>
    intro acc h
    obtain ⟨v, hv⟩ := h a (List.mem_cons_self ..)
    obtain ⟨d', h1, h2, h3⟩ := ih (acc.set a v) (fun id hid => h id (List.mem_cons_of_mem _ hid))
    refine ⟨d', ?_, ?_, ?_⟩
    · simp only [List.foldlM_cons, hv]
      exact h1
    · intro k
      rw [h2, PyDict.get?_set]
      by_cases hk : k = a
      · subst hk; simp [hv]
      · by_cases hkt : k ∈ t
        · simp [hkt, hk]
        · simp [hkt, hk]
    · intro hnd hnot
      have hnd' := List.nodup_cons.1 hnd
      have hka : a ∉ acc.keys := hnot a (List.mem_cons_self ..)
      rw [h3 hnd'.2 (by
        intro id hid
        rw [keys_set_new acc a v hka]
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨hnot id (List.mem_cons_of_mem _ hid), fun e => hnd'.1 (e ▸ hid)⟩),
        keys_set_new acc a v hka]
      simp

/-- `async_reorder` with a list of ids that has the same members as the keys:
it succeeds, the lookups are unchanged and, when the ids are distinct, the
keys are exactly the ids in the given order. -/
theorem reorderData_spec {E : Type} (data : PyDict E) (ids : List String) (msg : String)
    (h : setEq ids data.keys = true) :
    ∃ d', reorderData data ids msg = .ok d' ∧ (∀ k, d'.get? k = data.get? k) ∧
      (ids.Nodup → d'.keys = ids) := by
  have hsub : ∀ k, k ∈ ids ↔ k ∈ data.keys := by
    intro k
    simp only [setEq, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
    exact ⟨fun hk => h.1 k hk, fun hk => h.2 k hk⟩
  have hall : ∀ id ∈ ids, ∃ v, data.get? id = some v := by
    intro id hid
    have := (mem_keys_iff _ _).1 ((hsub id).1 hid)
    exact (PyDict.contains_iff _ _).1 this
  obtain ⟨d', h1, h2, h3⟩ := reorder_foldlM data ids [] hall
  refine ⟨d', ?_, ?_, ?_⟩
  · simp only [reorderData, h, ite_true]; exact h1
  · intro k
    rw [h2]
    by_cases hk : k ∈ ids
    · simp [hk]
    · simp only [hk, ite_false, PyDict.get?]
      have : ¬ data.contains k = true := fun hc => hk ((hsub k).2 ((mem_keys_iff _ _).2 hc))
      cases hg : data.get? k
      · rfl
      · exact absurd (by simp [PyDict.contains, hg]) this
  · intro hnd
    simpa [PyDict.keys] using h3 hnd (by simp [PyDict.keys])

/-- `async_reorder` with ids that do not have exactly the keys' members raises
`ValueError` with the registry's message. -/
theorem reorderData_error {E : Type} (data : PyDict E) (ids : List String) (msg : String)
    (h : setEq ids data.keys = false) :
    reorderData data ids msg = .error (.valueError msg) := by
  simp [reorderData, h]
  rfl

end HALean.Registry
