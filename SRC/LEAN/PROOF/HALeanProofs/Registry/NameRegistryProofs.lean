/-
  Lemmas about `NameRegistry.lean`: dict operations, `normalize_name`, and the
  invariant of a normalized-name container (`NNItems.Inv`) with its
  preservation by `__setitem__` / `__delitem__`. Used by the `*Spec.lean`
  files.
-/
import CODE.HALean.Registry.NameRegistry
import PROOF.HALeanProofs.Core.ServiceRegistryProofs

namespace HALean.Registry

/-! ## `PyDict` -/

namespace PyDict
variable {α : Type}

theorem get?_cons (a : String) (b : α) (t : PyDict α) (k : String) :
    PyDict.get? ((a, b) :: t) k = if a = k then some b else PyDict.get? t k := rfl

theorem get?_set (d : PyDict α) (k k' : String) (v : α) :
    (d.set k v).get? k' = if k' = k then some v else d.get? k' := by
  induction d with
  | nil =>
    by_cases hk : k' = k
    · subst hk; simp [set, get?]
    · simp [set, get?, hk, Ne.symm hk]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    simp only [set]
    by_cases ha : a = k
    · subst ha
      by_cases hk : k' = a
      · subst hk; simp [get?_cons]
      · simp [get?_cons, hk, Ne.symm hk]
    · simp only [ha, ite_false]
      by_cases hk : k' = k
      · subst hk
        have : a ≠ k' := ha
        simp [get?_cons, this, ih]
      · by_cases h3 : a = k'
        · subst h3; simp [get?_cons, hk]
        · simp [get?_cons, h3, ih, hk]

theorem get?_filter (d : PyDict α) (k k' : String) :
    PyDict.get? (d.filter (fun p => p.1 != k)) k' = if k' = k then none else d.get? k' := by
  induction d with
  | nil => simp [get?]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    by_cases ha : a = k
    · subst ha
      have : (List.filter (fun p => p.1 != a) ((a, b) :: t)) = List.filter (fun p => p.1 != a) t := by
        simp [List.filter]
      rw [this, ih]
      by_cases hk : k' = a
      · subst hk; simp [get?_cons]
      · simp [get?_cons, hk, Ne.symm hk]
    · have : (List.filter (fun p => p.1 != k) ((a, b) :: t)) = (a, b) :: List.filter (fun p => p.1 != k) t := by
        have h' : (a != k) = true := by simpa using ha
        simp [List.filter, h']
      rw [this, get?_cons, ih]
      by_cases hk : k' = k
      · subst hk
        have : a ≠ k' := ha
        simp [this, get?_cons]
      · simp [get?_cons, hk]

theorem get?_del {d d' : PyDict α} {k : String} (h : d.del k = some d') (k' : String) :
    d'.get? k' = if k' = k then none else d.get? k' := by
  unfold del at h
  split at h
  · cases h; exact get?_filter d k k'
  · cases h

theorem del_isSome (d : PyDict α) (k : String) : (d.del k).isSome = d.contains k := by
  unfold del; split <;> simp_all

theorem contains_iff (d : PyDict α) (k : String) : d.contains k = true ↔ ∃ v, d.get? k = some v := by
  unfold contains; cases d.get? k <;> simp

theorem contains_set (d : PyDict α) (k k' : String) (v : α) :
    (d.set k v).contains k' = (decide (k' = k) || d.contains k') := by
  unfold contains; rw [get?_set]; by_cases h : k' = k <;> simp [h]

end PyDict

/-! ## `normalize_name` -/

theorem toList_casefold (s : String) : (casefold s).toList = s.toList.map Char.toLower := by
  simp [casefold]

theorem toList_normalizeName (s : String) :
    (normalizeName s).toList = (s.toList.map Char.toLower).filter (· != ' ') := by
  simp [normalizeName, removeSpaces, toList_casefold]


theorem toLower_eq_space (c : Char) : c.toLower = ' ' ↔ c = ' ' := by
  constructor
  · intro h
    unfold Char.toLower at h
    split at h
    · rename_i hc
      exfalso
      have h1 := hc.1
      have h2 := hc.2
      have h3 := congrArg UInt32.toNat (congrArg Char.val h)
      simp only [UInt32.le_iff_toNat_le, UInt32.toNat_add] at h1 h2 h3
      simp at h1 h2 h3
      omega
    · exact h
  · rintro rfl; decide

theorem normalizeName_toList (s : String) :
    (normalizeName s).toList = (s.toList.map Char.toLower).filter (· != ' ') :=
  toList_normalizeName s

private theorem map_toLower_idem (l : List Char) :
    (l.map Char.toLower).map Char.toLower = l.map Char.toLower := by
  simp [List.map_map, Function.comp_def, HALean.Core.Char.toLower_idem]

private theorem filter_map_toLower (l : List Char) :
    (l.filter (· != ' ')).map Char.toLower = (l.map Char.toLower).filter (· != ' ') := by
  induction l with
  | nil => simp
  | cons c t ih =>
    by_cases h : c = ' '
    · subst h; simp [ih]
    · have h2 : c.toLower ≠ ' ' := fun e => h ((toLower_eq_space c).1 e)
      simp [h, h2, ih]

/-- `normalize_name` is idempotent: normalizing a normalized name changes
nothing. -/
theorem normalizeName_idem (s : String) : normalizeName (normalizeName s) = normalizeName s := by
  apply String.toList_injective
  rw [normalizeName_toList, normalizeName_toList, filter_map_toLower,
      map_toLower_idem, List.filter_filter]
  simp

/-- A normalized name has no space in it. -/
theorem normalizeName_no_space (s : String) : ' ' ∉ (normalizeName s).toList := by
  rw [normalizeName_toList]
  simp

/-- `normalize_name` is a character-wise map followed by a deletion, so it
distributes over concatenation. -/
theorem normalizeName_append (a b : String) :
    normalizeName (a ++ b) = normalizeName a ++ normalizeName b := by
  apply String.toList_injective
  simp [normalizeName_toList, String.toList_append, List.filter_append]

/-- Spaces are ignored: appending one does not change the normalized name. -/
theorem normalizeName_append_space (a : String) : normalizeName (a ++ " ") = normalizeName a := by
  rw [normalizeName_append]
  apply String.toList_injective
  simp [normalizeName_toList, String.toList_append]


/-! ## The invariant of a normalized-name container -/

namespace NNItems
variable {E : Type} [NNEntry E]

/-- The container is consistent: `_normalized_names` maps exactly the
normalized names of the stored entries to those entries, and no two keys hold
entries with the same normalized name. -/
structure Inv (it : NNItems E) : Prop where
  /-- every stored entry is in the name index under its normalized name -/
  names_of_data : ∀ k e, it.data.get? k = some e →
    it.names.get? (NNEntry.normalizedName e) = some e
  /-- every indexed entry is stored, under the name it is indexed by -/
  data_of_names : ∀ n e, it.names.get? n = some e →
    NNEntry.normalizedName e = n ∧ ∃ k, it.data.get? k = some e
  /-- two stored entries with the same normalized name have the same key -/
  unique : ∀ k₁ k₂ e₁ e₂, it.data.get? k₁ = some e₁ → it.data.get? k₂ = some e₂ →
    NNEntry.normalizedName e₁ = NNEntry.normalizedName e₂ → k₁ = k₂

theorem inv_empty : Inv (E := E) {} where
  names_of_data := by simp [PyDict.get?]
  data_of_names := by simp [PyDict.get?]
  unique := by simp [PyDict.get?]

/-- Setting key `key` to `e` in both the data and the name index keeps the
container consistent, given what the other keys hold. -/
theorem inv_of_set (dd nm : PyDict E) (key : String) (e : E)
    (H1 : ∀ k e', k ≠ key → dd.get? k = some e' → nm.get? (NNEntry.normalizedName e') = some e')
    (H2 : ∀ m x, m ≠ NNEntry.normalizedName e → nm.get? m = some x →
      NNEntry.normalizedName x = m ∧ ∃ k, k ≠ key ∧ dd.get? k = some x)
    (H3 : ∀ k e', k ≠ key → dd.get? k = some e' → NNEntry.normalizedName e' ≠ NNEntry.normalizedName e)
    (H4 : ∀ k₁ k₂ e₁ e₂, k₁ ≠ key → k₂ ≠ key → dd.get? k₁ = some e₁ → dd.get? k₂ = some e₂ →
      NNEntry.normalizedName e₁ = NNEntry.normalizedName e₂ → k₁ = k₂) :
    Inv ({ data := dd.set key e, names := nm.set (NNEntry.normalizedName e) e } : NNItems E) where
  names_of_data := by
    intro k e' h
    simp only [PyDict.get?_set] at h ⊢
    by_cases hk : k = key
    · simp [hk] at h; subst h; simp
    · simp [hk] at h
      have := H3 k e' hk h
      simp [this, H1 k e' hk h]
  data_of_names := by
    intro m x h
    simp only [PyDict.get?_set] at h ⊢
    by_cases hm : m = NNEntry.normalizedName e
    · simp [hm] at h; subst h; exact ⟨hm.symm, key, by simp⟩
    · simp [hm] at h
      obtain ⟨h1, k, hk, h2⟩ := H2 m x hm h
      exact ⟨h1, k, by simp [hk, h2]⟩
  unique := by
    intro k₁ k₂ e₁ e₂ h1 h2 hn
    simp only [PyDict.get?_set] at h1 h2
    by_cases hk1 : k₁ = key <;> by_cases hk2 : k₂ = key
    · rw [hk1, hk2]
    · simp [hk1, hk2] at h1 h2; subst h1
      exact absurd hn.symm (H3 k₂ e₂ hk2 h2)
    · simp [hk1, hk2] at h1 h2; subst h2
      exact absurd hn (H3 k₁ e₁ hk1 h1)
    · simp [hk1, hk2] at h1 h2
      exact H4 k₁ k₂ e₁ e₂ hk1 hk2 h1 h2 hn


open PyDict in
/-- `items[key] = entry` for a new key stores the entry and indexes its name. -/
theorem setItem_new_key (it : NNItems E) (h : Inv it) (key : String) (e : E)
    (hk : it.data.get? key = none) (hn : it.names.get? (NNEntry.normalizedName e) = none) :
    ∃ it', it.setItem key e = .ok it' ∧ Inv it' ∧ it'.data = it.data.set key e ∧
      it'.names = it.names.set (NNEntry.normalizedName e) e := by
  have hc : it.data.contains key = false := by simp [PyDict.contains, hk]
  refine ⟨{ data := it.data.set key e, names := it.names.set (NNEntry.normalizedName e) e }, ?_, ?_, rfl, rfl⟩
  · show (NNItems.ops.setItem it key e) = _
    simp only [ItemOps.setItem, ops, hc]
    rfl
  · apply inv_of_set
    · intro k e' _ h1; exact h.names_of_data k e' h1
    · intro m x _ h1
      obtain ⟨h2, k, h3⟩ := h.data_of_names m x h1
      refine ⟨h2, k, ?_, h3⟩
      rintro rfl; simp [hk] at h3
    · intro k e' _ h1 heq
      have := h.names_of_data k e' h1
      rw [heq, hn] at this; cases this
    · intro k₁ k₂ e₁ e₂ _ _ h1 h2 hn'; exact h.unique k₁ k₂ e₁ e₂ h1 h2 hn'

open PyDict in
/-- `items[key] = entry` for an existing key whose name is unchanged or free:
the container stays consistent, the key's entry is replaced and the name index
now has the new entry under its (possibly new) name. -/
theorem setItem_existing (it : NNItems E) (h : Inv it) (key : String) (e old : E)
    (hk : it.data.get? key = some old)
    (hn : NNEntry.normalizedName e = NNEntry.normalizedName old ∨
      it.names.get? (NNEntry.normalizedName e) = none) :
    ∃ it', it.setItem key e = .ok it' ∧ Inv it' ∧ it'.data = it.data.set key e ∧ it'.names = PyDict.set (it.names.filter (fun p => p.1 != NNEntry.normalizedName old)) (NNEntry.normalizedName e) e := by
  have hc : it.data.contains key = true := by simp [PyDict.contains, hk]
  have hno : it.names.get? (NNEntry.normalizedName old) = some old := h.names_of_data key old hk
  have hdel : it.names.del (NNEntry.normalizedName old) =
      some (it.names.filter (fun p => p.1 != NNEntry.normalizedName old)) := by
    simp [PyDict.del, PyDict.contains, hno]
  have hchk : ¬ (NNEntry.normalizedName e != NNEntry.normalizedName old &&
      (it.names.get? (NNEntry.normalizedName e)).isSome) = true := by
    rcases hn with hn | hn <;> simp [hn]
  refine ⟨{ data := it.data.set key e, names := PyDict.set (it.names.filter (fun p => p.1 != NNEntry.normalizedName old)) (NNEntry.normalizedName e) e }, ?_, ?_, rfl, rfl⟩
  · show (NNItems.ops.setItem it key e) = _
    simp only [ItemOps.setItem, ops, hc, ite_true, unindexBase, hk]
    simp only [hchk, hdel]
    rfl
  · have hn1 : ∀ m, (PyDict.get? (it.names.filter (fun p => p.1 != NNEntry.normalizedName old)) m) =
        if m = NNEntry.normalizedName old then none else it.names.get? m := fun m =>
      PyDict.get?_filter _ _ _
    apply inv_of_set
    · intro k e' hk' h1
      have hne : NNEntry.normalizedName e' ≠ NNEntry.normalizedName old := fun heq =>
        hk' (h.unique k key e' old h1 hk heq)
      simp [hn1, hne, h.names_of_data k e' h1]
    · intro m x _ h1
      simp only [hn1] at h1
      by_cases hm : m = NNEntry.normalizedName old
      · simp [hm] at h1
      · simp [hm] at h1
        obtain ⟨h2, k, h3⟩ := h.data_of_names m x h1
        refine ⟨h2, k, ?_, h3⟩
        rintro rfl
        rw [hk] at h3; cases h3
        exact hm h2.symm
    · intro k e' hk' h1 heq
      rcases hn with hn | hn
      · exact hk' (h.unique k key e' old h1 hk (heq.trans hn))
      · have := h.names_of_data k e' h1
        rw [heq, hn] at this; cases this
    · intro k₁ k₂ e₁ e₂ _ _ h1 h2 hn'; exact h.unique k₁ k₂ e₁ e₂ h1 h2 hn'

/-- `items[key] = entry` for an existing key, when the new normalized name
differs from the old one and is already taken: `ValueError`, with Python's
message. -/
theorem setItem_name_in_use (it : NNItems E) (key : String) (e old : E)
    (hk : it.data.get? key = some old)
    (hne : NNEntry.normalizedName e ≠ NNEntry.normalizedName old)
    (hin : it.names.get? (NNEntry.normalizedName e) ≠ none) :
    it.setItem key e = .error (.valueError
      s!"The name {NNEntry.name e} ({NNEntry.normalizedName e}) is already in use") := by
  have hc : it.data.contains key = true := by simp [PyDict.contains, hk]
  have hs : (it.names.get? (NNEntry.normalizedName e)).isSome = true := by
    cases h : it.names.get? (NNEntry.normalizedName e) <;> simp_all
  show (NNItems.ops.setItem it key e) = _
  simp only [ItemOps.setItem, ops, hc, ite_true, unindexBase, hk]
  simp [hne, hs]
  rfl

/-- `del items[key]` of a missing key is a `KeyError`. -/
theorem delItem_missing (it : NNItems E) (key : String) (hk : it.data.get? key = none) :
    it.delItem key = .error (.keyError key) := by
  show (NNItems.ops.delItem it key) = _
  simp only [ItemOps.delItem, ops, unindexBase, hk]
  rfl

open PyDict in
/-- `del items[key]` of a stored key: the key and its normalized name are gone
from the data and from the name index, other keys are untouched, and the
container stays consistent. -/
theorem delItem_existing (it : NNItems E) (h : Inv it) (key : String) (old : E)
    (hk : it.data.get? key = some old) :
    ∃ it', it.delItem key = .ok it' ∧ Inv it' ∧ it'.data.get? key = none ∧
      it'.names.get? (NNEntry.normalizedName old) = none ∧
      (∀ k, k ≠ key → it'.data.get? k = it.data.get? k) := by
  have hno : it.names.get? (NNEntry.normalizedName old) = some old := h.names_of_data key old hk
  have hdel : it.names.del (NNEntry.normalizedName old) =
      some (it.names.filter (fun p => p.1 != NNEntry.normalizedName old)) := by
    simp [PyDict.del, PyDict.contains, hno]
  have hdd : it.data.del key = some (it.data.filter (fun p => p.1 != key)) := by
    simp [PyDict.del, PyDict.contains, hk]
  have hn1 : ∀ m, (PyDict.get? (it.names.filter (fun p => p.1 != NNEntry.normalizedName old)) m) =
      if m = NNEntry.normalizedName old then none else it.names.get? m := fun m =>
    PyDict.get?_filter _ _ _
  have hd1 : ∀ k, (PyDict.get? (it.data.filter (fun p => p.1 != key)) k) =
      if k = key then none else it.data.get? k := fun k => PyDict.get?_filter _ _ _
  refine ⟨{ data := it.data.filter (fun p => p.1 != key), names := it.names.filter (fun p => p.1 != NNEntry.normalizedName old) }, ?_, ?_, ?_, ?_, ?_⟩
  · show (NNItems.ops.delItem it key) = _
    simp only [ItemOps.delItem, ops, unindexBase, hk, hdel]
    show (match PyDict.del it.data key with
      | some d => (Except.ok ({ data := d, names := it.names.filter (fun p => p.1 != NNEntry.normalizedName old) } : NNItems E) : Except RegError (NNItems E))
      | none => throw (RegError.keyError key)) = _
    rw [hdd]
  · constructor
    · intro k e' h1
      simp only [hd1] at h1
      by_cases hkk : k = key
      · simp [hkk] at h1
      · simp [hkk] at h1
        have hne : NNEntry.normalizedName e' ≠ NNEntry.normalizedName old := fun heq =>
          hkk (h.unique k key e' old h1 hk heq)
        simp [hn1, hne, h.names_of_data k e' h1]
    · intro m x h1
      simp only [hn1] at h1
      by_cases hm : m = NNEntry.normalizedName old
      · simp [hm] at h1
      · simp [hm] at h1
        obtain ⟨h2, k, h3⟩ := h.data_of_names m x h1
        refine ⟨h2, k, ?_⟩
        have hkk : k ≠ key := by
          rintro rfl
          rw [hk] at h3; cases h3
          exact hm h2.symm
        simp [hd1, hkk, h3]
    · intro k₁ k₂ e₁ e₂ h1 h2 hn'
      simp only [hd1] at h1 h2
      by_cases a : k₁ = key <;> by_cases b : k₂ = key <;> simp_all
      exact h.unique k₁ k₂ e₁ e₂ h1 h2 hn'
  · simp [hd1]
  · simp [hn1]
  · intro k hkk; simp [hd1, hkk]


open PyDict in
/-- `del items[key]` of a stored key, as a value. -/
theorem delItem_eq (it : NNItems E) (h : Inv it) (key : String) (old : E)
    (hk : it.data.get? key = some old) :
    it.delItem key = .ok { data := it.data.filter (fun p => p.1 != key), names := it.names.filter (fun p => p.1 != NNEntry.normalizedName old) } := by
  have hno : it.names.get? (NNEntry.normalizedName old) = some old := h.names_of_data key old hk
  have hdel : it.names.del (NNEntry.normalizedName old) =
      some (it.names.filter (fun p => p.1 != NNEntry.normalizedName old)) := by
    simp [PyDict.del, PyDict.contains, hno]
  have hdd : it.data.del key = some (it.data.filter (fun p => p.1 != key)) := by
    simp [PyDict.del, PyDict.contains, hk]
  show (NNItems.ops.delItem it key) = _
  simp only [ItemOps.delItem, ops, unindexBase, hk, hdel]
  show (match PyDict.del it.data key with
    | some d => (Except.ok ({ data := d, names := it.names.filter (fun p => p.1 != NNEntry.normalizedName old) } : NNItems E) : Except RegError (NNItems E))
    | none => throw (RegError.keyError key)) = _
  rw [hdd]

end NNItems

namespace NNItems
variable {E : Type} [NNEntry E]
open PyDict in
/-- The base `_unindex_entry` of a stored key, when the replacement's name is
unchanged or free: it drops the old name from the name index. -/
theorem unindexBase_some_eq (it : NNItems E) (h : Inv it) (key : String) (e old : E)
    (hk : it.data.get? key = some old)
    (hn : NNEntry.normalizedName e = NNEntry.normalizedName old ∨
      it.names.get? (NNEntry.normalizedName e) = none) :
    it.unindexBase key (some e) =
      .ok { it with names := it.names.filter (fun p => p.1 != NNEntry.normalizedName old) } := by
  have hno : it.names.get? (NNEntry.normalizedName old) = some old := h.names_of_data key old hk
  have hdel : it.names.del (NNEntry.normalizedName old) =
      some (it.names.filter (fun p => p.1 != NNEntry.normalizedName old)) := by
    simp [PyDict.del, PyDict.contains, hno]
  have hchk : ¬ (NNEntry.normalizedName e != NNEntry.normalizedName old &&
      (it.names.get? (NNEntry.normalizedName e)).isSome) = true := by
    rcases hn with hn | hn <;> simp [hn]
  simp only [unindexBase, hk, hchk, hdel]
  rfl

/-- The base `_unindex_entry` refuses a replacement whose normalized name
differs from the old one and is already indexed. -/
theorem unindexBase_name_in_use (it : NNItems E) (key : String) (e old : E)
    (hk : it.data.get? key = some old)
    (hne : NNEntry.normalizedName e ≠ NNEntry.normalizedName old)
    (hin : it.names.get? (NNEntry.normalizedName e) ≠ none) :
    it.unindexBase key (some e) = .error (.valueError
      s!"The name {NNEntry.name e} ({NNEntry.normalizedName e}) is already in use") := by
  have hs : (it.names.get? (NNEntry.normalizedName e)).isSome = true := by
    cases h : it.names.get? (NNEntry.normalizedName e) <;> simp_all
  simp only [unindexBase, hk]
  simp [hne, hs]
  rfl

open PyDict in
/-- The base `_unindex_entry` of a stored key without a replacement. -/
theorem unindexBase_none_eq (it : NNItems E) (h : Inv it) (key : String) (old : E)
    (hk : it.data.get? key = some old) :
    it.unindexBase key none =
      .ok { it with names := it.names.filter (fun p => p.1 != NNEntry.normalizedName old) } := by
  have hno : it.names.get? (NNEntry.normalizedName old) = some old := h.names_of_data key old hk
  have hdel : it.names.del (NNEntry.normalizedName old) =
      some (it.names.filter (fun p => p.1 != NNEntry.normalizedName old)) := by
    simp [PyDict.del, PyDict.contains, hno]
  simp only [unindexBase, hk, hdel]
  rfl

end NNItems

/-- `f <$> x` succeeds exactly when `x` does. -/
theorem exceptMap_eq_ok {ε α β : Type} (f : α → β) (x : Except ε α) (b : β)
    (h : f <$> x = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, by simpa [Functor.map, Except.map] using h⟩

end HALean.Registry
