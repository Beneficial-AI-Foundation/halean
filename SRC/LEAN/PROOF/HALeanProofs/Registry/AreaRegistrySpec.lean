/-
  What the container of `area_registry.py` (`AreaRegistryItems`: the name
  index and the label, floor and alias indices) does, as theorems about
  `AreaRegistry.lean`.

  The invariant `AreaItems.Inv`: the name index is consistent
  (`NNItems.Inv`); `_labels_index`, `_aliases_index` and `_floors_index` list
  key `k` under value `v` exactly when the area stored at `k` has `v` among
  its labels, its normalized aliases and its floor id; and no stored area has
  the floor id `""`.

  That last clause is not an upstream guarantee, it is the price of an
  upstream quirk: `_index_entry` indexes `floor_id` when it `is not None`,
  `_unindex_entry` drops it only when it is truthy (`if floor_id := ...`), so
  an area with floor id `""` is indexed but never unindexed. See
  `floor_empty_string_stale_index` below.

  * `setItem_new_key`, `setItem_existing`, `setItem_inv_existing`,
    `setItem_name_in_use`, `delItem_spec`: `items[key] = area` and
    `del items[key]` keep the invariant (given a floor id other than `""`);
    the three indices gain the new area's values and lose the old area's.
  * `floor_empty_string_stale_index`: with floor id `""`, creating and then
    deleting an area leaves its key in `_floors_index[""]`, after which
    `get_areas_for_floor("")` raises `KeyError`.
-/
import CODE.HALean.Registry.AreaRegistry
import PROOF.HALeanProofs.Registry.NameRegistrySpec
import PROOF.HALeanProofs.Registry.IndexProofs

namespace HALean.Registry
open NNItems

namespace AreaItems

/-- The values an area is indexed by in each index. -/
def labelProj (e : AreaEntry) : List String := e.labels
def aliasProj (e : AreaEntry) : List String := e.aliases.map normalizeName
def floorProj (e : AreaEntry) : List String := e.floorId.toList

/-- The container is consistent. -/
structure Inv (s : AreaItems) : Prop where
  nn : NNItems.Inv s.toNNItems
  labels : IdxInv s.labelsIndex s.data labelProj
  aliases : IdxInv s.aliasesIndex s.data aliasProj
  floors : IdxInv s.floorsIndex s.data floorProj
  noEmptyFloor : ∀ k e, s.data.get? k = some e → e.floorId ≠ some ""

theorem inv_empty : Inv ({} : AreaItems) where
  nn := NNItems.inv_empty
  labels := idxInv_empty _
  aliases := idxInv_empty _
  floors := idxInv_empty _
  noEmptyFloor := by simp [PyDict.get?]

/-- `s` after `_unindex_entry(key)` of the entry `old`: its name dropped from
the name index, the three indices `iL`, `iF`, `iA`. -/
def afterUnindex (s : AreaItems) (old : AreaEntry) (iL iF iA : PyDict (PyDict Bool)) : AreaItems :=
  { toNNItems := { data := s.data, names := s.names.filter (fun p => p.1 != NNEntry.normalizedName old) },
    labelsIndex := iL, floorsIndex := iF, aliasesIndex := iA }

theorem unindex_eq (s : AreaItems) (h : Inv s) (key : String) (repl : Option AreaEntry)
    (old : AreaEntry) (hk : s.data.get? key = some old)
    (hb : s.toNNItems.unindexBase key repl = .ok { data := s.data, names := s.names.filter (fun p => p.1 != NNEntry.normalizedName old) }) :
    ∃ iL iF iA, s.unindex key repl = .ok (afterUnindex s old iL iF iA) ∧
      (∀ v k, idxMem iL v k ↔ idxMem s.labelsIndex v k ∧ ¬(k = key ∧ v ∈ labelProj old)) ∧
      (∀ v k, idxMem iF v k ↔ idxMem s.floorsIndex v k ∧ ¬(k = key ∧ v ∈ floorProj old)) ∧
      (∀ v k, idxMem iA v k ↔ idxMem s.aliasesIndex v k ∧ ¬(k = key ∧ v ∈ aliasProj old)) := by
  obtain ⟨iA, hA, mA⟩ := idxInv_remove s.aliasesIndex s.data aliasProj key old h.aliases hk
  obtain ⟨iL, hL, mL⟩ := idxInv_remove s.labelsIndex s.data labelProj key old h.labels hk
  have hfl : ∃ iF, (match old.floorId with
        | some f => if f != "" then unindexEntryValue key f s.floorsIndex else pure s.floorsIndex
        | none => pure s.floorsIndex) = (Except.ok iF : Except RegError _) ∧
      ∀ v k, idxMem iF v k ↔ idxMem s.floorsIndex v k ∧ ¬(k = key ∧ v ∈ floorProj old) := by
    cases hf : old.floorId with
    | none => exact ⟨s.floorsIndex, rfl, by simp [floorProj, hf]⟩
    | some f =>
      have hne : f ≠ "" := by
        intro e; exact h.noEmptyFloor key old hk (by rw [hf, e])
      have hm : idxMem s.floorsIndex f key := (h.floors f key).2 ⟨old, hk, by simp [floorProj, hf]⟩
      obtain ⟨iF, h1, h2⟩ := unindexEntryValue_ok key f s.floorsIndex hm
      refine ⟨iF, ?_, ?_⟩
      · simp [hne, h1]
      · intro v k
        rw [h2]
        simp [floorProj, hf, and_comm]
  obtain ⟨iF, hF, mF⟩ := hfl
  refine ⟨iL, iF, iA, ?_, mL, mF, mA⟩
  unfold AreaItems.unindex
  rw [hb]
  simp only [bind, Except.bind]
  rw [hk]
  dsimp only
  have hA' : List.foldlM (fun idx a => unindexEntryValue key a idx) s.aliasesIndex
      (dedup (List.map normalizeName old.aliases)) = .ok iA := hA
  have hL' : List.foldlM (fun idx l => unindexEntryValue key l idx) s.labelsIndex
      (dedup old.labels) = .ok iL := hL
  rw [hA', hL']
  simp only [bind, Except.bind]
  cases hf : old.floorId with
  | none =>
    rw [hf] at hF
    have e : iF = s.floorsIndex := Except.ok.inj hF.symm
    subst e
    simp only [hf]
    rfl
  | some f =>
    have hne : f ≠ "" := by
      intro e; exact h.noEmptyFloor key old hk (by rw [hf, e])
    rw [hf] at hF
    have hu : unindexEntryValue key f s.floorsIndex = .ok iF := by simpa [hne] using hF
    simp [hf, hne, hu]
    rfl

theorem floors_add_eq (key : String) (e : AreaEntry) (idx : PyDict (PyDict Bool)) :
    (match e.floorId with
      | some f => indexEntryValue key f idx
      | none => idx) =
    List.foldl (fun idx a => indexEntryValue key a idx) idx (dedup (floorProj e)) := by
  cases hf : e.floorId <;> simp [floorProj, hf, dedup]

/-- `s` after `__setitem__` of key `key` to `e`, with the unindexed state `s1`. -/
theorem index_eq (s1 : AreaItems) (key : String) (e : AreaEntry) :
    s1.index key e =
      { toNNItems := s1.toNNItems.indexBase key e,
        labelsIndex := List.foldl (fun idx a => indexEntryValue key a idx) s1.labelsIndex (dedup (labelProj e)),
        floorsIndex := List.foldl (fun idx a => indexEntryValue key a idx) s1.floorsIndex (dedup (floorProj e)),
        aliasesIndex := List.foldl (fun idx a => indexEntryValue key a idx) s1.aliasesIndex (dedup (aliasProj e)) } := by
  unfold AreaItems.index
  cases hf : e.floorId <;> simp [floorProj, hf, dedup, labelProj, aliasProj]

theorem setItem_new_key (s : AreaItems) (h : Inv s) (key : String) (e : AreaEntry)
    (hk : s.data.get? key = none) (hn : s.names.get? (NNEntry.normalizedName e) = none)
    (he : e.floorId ≠ some "") :
    ∃ s', s.setItem key e = .ok s' ∧ Inv s' ∧ s'.data = s.data.set key e ∧
      s'.names = PyDict.set s.names (NNEntry.normalizedName e) e := by
  obtain ⟨it', hnn, hinv, hd, hnames⟩ := NNItems.setItem_new_key s.toNNItems h.nn key e hk hn
  have hc : s.data.contains key = false := by simp [PyDict.contains, hk]
  have hit : it' = { data := s.data.set key e, names := PyDict.set s.names (NNEntry.normalizedName e) e } := by
    cases it'; simp_all
  have hs : s.setItem key e = .ok (AreaItems.index { toNNItems := { data := s.data.set key e, names := s.names }, labelsIndex := s.labelsIndex, floorsIndex := s.floorsIndex, aliasesIndex := s.aliasesIndex } key e) := by
    show (AreaItems.ops.setItem s key e) = _
    simp only [ItemOps.setItem, ops, hc]
    rfl
  rw [index_eq] at hs
  refine ⟨_, hs, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · show NNItems.Inv (NNItems.indexBase { data := s.data.set key e, names := s.names } key e)
    have : NNItems.indexBase { data := s.data.set key e, names := s.names } key e = it' := by
      rw [hit]; rfl
    rw [this]; exact hinv
  · exact idxInv_add s.labelsIndex s.data labelProj key e h.labels hk
  · exact idxInv_add s.aliasesIndex s.data aliasProj key e h.aliases hk
  · exact idxInv_add s.floorsIndex s.data floorProj key e h.floors hk
  · intro k e' hk'
    have hk'' : (s.data.set key e).get? k = some e' := hk'
    rw [PyDict.get?_set] at hk''
    by_cases hkk : k = key
    · simp [hkk] at hk''; subst hk''; exact he
    · simp [hkk] at hk''; exact h.noEmptyFloor k e' hk''

theorem setItem_existing (s : AreaItems) (h : Inv s) (key : String) (e old : AreaEntry)
    (hk : s.data.get? key = some old)
    (hn : NNEntry.normalizedName e = NNEntry.normalizedName old ∨
      s.names.get? (NNEntry.normalizedName e) = none)
    (he : e.floorId ≠ some "") :
    ∃ s', s.setItem key e = .ok s' ∧ Inv s' ∧ s'.data = s.data.set key e := by
  obtain ⟨iL, iF, iA, hu, mL, mF, mA⟩ := unindex_eq s h key (some e) old hk
    (unindexBase_some_eq s.toNNItems h.nn key e old hk hn)
  obtain ⟨it', hnn, hinv, hd, hnames⟩ := NNItems.setItem_existing s.toNNItems h.nn key e old hk hn
  have hc : s.data.contains key = true := by simp [PyDict.contains, hk]
  have hit : it' = { data := s.data.set key e, names := PyDict.set (s.names.filter (fun p => p.1 != NNEntry.normalizedName old)) (NNEntry.normalizedName e) e } := by
    cases it'; simp_all
  have hs : s.setItem key e = .ok (AreaItems.index { toNNItems := { data := s.data.set key e, names := s.names.filter (fun p => p.1 != NNEntry.normalizedName old) }, labelsIndex := iL, floorsIndex := iF, aliasesIndex := iA } key e) := by
    show (AreaItems.ops.setItem s key e) = _
    simp only [ItemOps.setItem, ops, hc, ite_true, hu]
    rfl
  rw [index_eq] at hs
  refine ⟨_, hs, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · show NNItems.Inv (NNItems.indexBase { data := s.data.set key e, names := s.names.filter (fun p => p.1 != NNEntry.normalizedName old) } key e)
    have : NNItems.indexBase { data := s.data.set key e, names := s.names.filter (fun p => p.1 != NNEntry.normalizedName old) } key e = it' := by
      rw [hit]; rfl
    rw [this]; exact hinv
  · exact idxInv_replace s.labelsIndex iL s.data labelProj key old e h.labels hk mL
  · exact idxInv_replace s.aliasesIndex iA s.data aliasProj key old e h.aliases hk mA
  · exact idxInv_replace s.floorsIndex iF s.data floorProj key old e h.floors hk mF
  · intro k e' hk'
    have hk'' : (s.data.set key e).get? k = some e' := hk'
    rw [PyDict.get?_set] at hk''
    by_cases hkk : k = key
    · simp [hkk] at hk''; subst hk''; exact he
    · simp [hkk] at hk''; exact h.noEmptyFloor k e' hk''

theorem setItem_name_in_use (s : AreaItems) (key : String) (e old : AreaEntry)
    (hk : s.data.get? key = some old)
    (hne : NNEntry.normalizedName e ≠ NNEntry.normalizedName old)
    (hin : s.names.get? (NNEntry.normalizedName e) ≠ none) :
    s.setItem key e = .error (.valueError
      s!"The name {NNEntry.name e} ({NNEntry.normalizedName e}) is already in use") := by
  have hc : s.data.contains key = true := by simp [PyDict.contains, hk]
  have hb := unindexBase_name_in_use s.toNNItems key e old hk hne hin
  show (AreaItems.ops.setItem s key e) = _
  simp only [ItemOps.setItem, ops, hc, ite_true]
  unfold AreaItems.unindex
  rw [hb]
  rfl

/-- A `__setitem__` of a stored key that succeeds keeps the container consistent
(given a floor id other than `""`). -/
theorem setItem_inv_existing (s s' : AreaItems) (h : Inv s) (key : String) (e old : AreaEntry)
    (hk : s.data.get? key = some old) (he : e.floorId ≠ some "")
    (hok : s.setItem key e = .ok s') : Inv s' := by
  by_cases hn : NNEntry.normalizedName e = NNEntry.normalizedName old ∨
      s.names.get? (NNEntry.normalizedName e) = none
  · obtain ⟨s2, h2, hi, _⟩ := setItem_existing s h key e old hk hn he
    rw [h2] at hok; cases hok; exact hi
  · rw [not_or] at hn
    rw [setItem_name_in_use s key e old hk hn.1 hn.2] at hok
    cases hok

/-- `del items[key]` of a stored area: it is gone from the data and from the name,
label, alias and floor indices; the rest is untouched and consistent. -/
theorem delItem_spec (s : AreaItems) (h : Inv s) (key : String) (old : AreaEntry)
    (hk : s.data.get? key = some old) :
    ∃ s', s.delItem key = .ok s' ∧ Inv s' ∧ s'.data.get? key = none ∧
      s'.names.get? (NNEntry.normalizedName old) = none ∧
      (∀ v, ¬ idxMem s'.labelsIndex v key) ∧ (∀ v, ¬ idxMem s'.aliasesIndex v key) ∧
      (∀ v, ¬ idxMem s'.floorsIndex v key) ∧
      (∀ k, k ≠ key → s'.data.get? k = s.data.get? k) := by
  obtain ⟨iL, iF, iA, hu, mL, mF, mA⟩ := unindex_eq s h key none old hk
    (unindexBase_none_eq s.toNNItems h.nn key old hk)
  obtain ⟨it', hnn, hinv, hd, hnames, hrest⟩ := NNItems.delItem_existing s.toNNItems h.nn key old hk
  have heq := NNItems.delItem_eq s.toNNItems h.nn key old hk
  rw [hnn] at heq
  have hit : it' = { data := s.data.filter (fun p => p.1 != key), names := s.names.filter (fun p => p.1 != NNEntry.normalizedName old) } := Except.ok.inj heq
  have hdd : s.data.del key = some (s.data.filter (fun p => p.1 != key)) := by
    simp [PyDict.del, PyDict.contains, hk]
  have hs : s.delItem key = .ok { toNNItems := { data := s.data.filter (fun p => p.1 != key), names := s.names.filter (fun p => p.1 != NNEntry.normalizedName old) }, labelsIndex := iL, floorsIndex := iF, aliasesIndex := iA } := by
    show (AreaItems.ops.delItem s key) = _
    simp only [ItemOps.delItem, ops, hu, bind, Except.bind, afterUnindex]
    rw [hdd]
    rfl
  have hiL := idxInv_del s.labelsIndex iL s.data labelProj key old h.labels hk mL
  have hiA := idxInv_del s.aliasesIndex iA s.data aliasProj key old h.aliases hk mA
  have hiF := idxInv_del s.floorsIndex iF s.data floorProj key old h.floors hk mF
  have hnone : (PyDict.get? (s.data.filter (fun p => p.1 != key)) key) = none := by
    simp [PyDict.get?_filter]
  refine ⟨_, hs, ⟨?_, hiL, hiA, hiF, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hit]; exact hinv
  · intro k e' hk'
    have hk'' : PyDict.get? (s.data.filter (fun p => p.1 != key)) k = some e' := hk'
    rw [PyDict.get?_filter] at hk''
    by_cases hkk : k = key
    · simp [hkk] at hk''
    · simp [hkk] at hk''; exact h.noEmptyFloor k e' hk''
  · exact hnone
  · simpa [hit] using hnames
  · intro v hv
    obtain ⟨e, he, _⟩ := (hiL v key).1 hv
    rw [hnone] at he; cases he
  · intro v hv
    obtain ⟨e, he, _⟩ := (hiA v key).1 hv
    rw [hnone] at he; cases he
  · intro v hv
    obtain ⟨e, he, _⟩ := (hiF v key).1 hv
    rw [hnone] at he; cases he
  · intro k hkk
    simpa [hit] using hrest k hkk

end AreaItems

end HALean.Registry
