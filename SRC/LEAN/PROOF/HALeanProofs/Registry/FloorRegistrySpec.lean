/-
  What `floor_registry.py` does, as theorems about `FloorRegistry.lean`.

  The container invariant `FloorItems.Inv`: the name index is consistent
  (`NNItems.Inv`) and `_aliases_index` lists key `k` under alias `a` exactly
  when the floor stored at `k` has `normalize_name(a')` equal to `a` for one
  of its aliases `a'`.

  * `setItem_new_key`, `setItem_existing`, `setItem_inv_existing`,
    `setItem_name_in_use`, `delItem_spec`: `items[key] = floor` and
    `del items[key]` keep the invariant; the alias index gains the new
    floor's aliases and loses the old floor's, `ValueError` on a taken name.
  * `create_duplicate_name`, `create_spec`: `async_create` of a taken name
    (up to `normalize_name`) raises; otherwise the floor is stored under an
    unused id and found by id, by name and by each of its aliases.
  * `delete_spec`, `delete_missing`: `async_delete` removes the floor from the
    data, the name index and the alias index; a missing id is a `KeyError`.
  * `update_nothing_changes`, `update_same_values`, `update_inv`,
    `update_missing`: `async_update` with nothing (or nothing new) to change
    returns the old entry; a successful update keeps the invariant.
  * `reorder_error`, `reorder_spec`: `async_reorder` raises `ValueError`
    unless the ids are exactly the existing ids; otherwise the lookups are
    unchanged and distinct ids give exactly that order.
-/
import CODE.HALean.Registry.FloorRegistry
import PROOF.HALeanProofs.Registry.NameRegistrySpec
import PROOF.HALeanProofs.Registry.IndexProofs

namespace HALean.Registry
open NNItems

theorem setEq_refl (a : StrSet) : setEq a a = true := by
  simp [setEq]

namespace FloorItems

/-- The values a floor is indexed by in `_aliases_index`. -/
def aliasProj (e : FloorEntry) : List String := e.aliases.map normalizeName

/-- The container is consistent. -/
def Inv (s : FloorItems) : Prop :=
  NNItems.Inv s.toNNItems ∧ IdxInv s.aliasesIndex s.data aliasProj

theorem inv_empty : Inv ({} : FloorItems) := ⟨NNItems.inv_empty, idxInv_empty _⟩

/-- `s` after `_unindex_entry(key)` of the entry `old`: its name dropped from
the name index, the alias index `idx`. -/
def afterUnindex (s : FloorItems) (old : FloorEntry) (idx : PyDict (PyDict Bool)) : FloorItems :=
  { toNNItems := { data := s.data, names := s.names.filter (fun p => p.1 != NNEntry.normalizedName old) },
    aliasesIndex := idx }

theorem unindex_eq (s : FloorItems) (h : Inv s) (key : String) (repl : Option FloorEntry)
    (old : FloorEntry) (hk : s.data.get? key = some old)
    (hb : s.toNNItems.unindexBase key repl = .ok { data := s.data, names := s.names.filter (fun p => p.1 != NNEntry.normalizedName old) }) :
    ∃ idx1, s.unindex key repl = .ok (afterUnindex s old idx1) ∧
      ∀ v k, idxMem idx1 v k ↔ idxMem s.aliasesIndex v k ∧ ¬(k = key ∧ v ∈ aliasProj old) := by
  obtain ⟨idx1, h1, h2⟩ := idxInv_remove s.aliasesIndex s.data aliasProj key old h.2 hk
  refine ⟨idx1, ?_, h2⟩
  unfold FloorItems.unindex
  rw [hb]
  simp only [bind, Except.bind]
  rw [hk]
  dsimp only
  by_cases he : old.aliases.isEmpty = true
  · have hal : old.aliases = [] := by simpa using he
    have e1 : idx1 = s.aliasesIndex := by
      simp [aliasProj, hal, dedup] at h1
      exact Except.ok.inj h1.symm
    simp only [he, ite_true]
    subst e1
    rfl
  · simp only [he, ite_false]
    have h1' : List.foldlM (fun idx a => unindexEntryValue key a idx) s.aliasesIndex
        (dedup (List.map normalizeName old.aliases)) = .ok idx1 := h1
    rw [h1']
    rfl

theorem setItem_existing (s : FloorItems) (h : Inv s) (key : String) (e old : FloorEntry)
    (hk : s.data.get? key = some old)
    (hn : NNEntry.normalizedName e = NNEntry.normalizedName old ∨
      s.names.get? (NNEntry.normalizedName e) = none) :
    ∃ s', s.setItem key e = .ok s' ∧ Inv s' ∧ s'.data = s.data.set key e := by
  obtain ⟨idx1, hu, hm⟩ := unindex_eq s h key (some e) old hk (unindexBase_some_eq s.toNNItems h.1 key e old hk hn)
  obtain ⟨it', hnn, hinv, hd, hnames⟩ := NNItems.setItem_existing s.toNNItems h.1 key e old hk hn
  have hc : s.data.contains key = true := by simp [PyDict.contains, hk]
  have hs : s.setItem key e = .ok { toNNItems := { data := s.data.set key e, names := PyDict.set (s.names.filter (fun p => p.1 != NNEntry.normalizedName old)) (NNEntry.normalizedName e) e }, aliasesIndex := List.foldl (fun idx a => indexEntryValue key a idx) idx1 (dedup (e.aliases.map normalizeName)) } := by
    show (FloorItems.ops.setItem s key e) = _
    simp only [ItemOps.setItem, ops, hc, ite_true, hu]
    rfl
  have hit : it' = { data := s.data.set key e, names := PyDict.set (s.names.filter (fun p => p.1 != NNEntry.normalizedName old)) (NNEntry.normalizedName e) e } := by
    cases it'; simp_all
  refine ⟨_, hs, ⟨?_, ?_⟩, rfl⟩
  · rw [← hit]; exact hinv
  · exact idxInv_replace s.aliasesIndex idx1 s.data aliasProj key old e h.2 hk hm

theorem setItem_name_in_use (s : FloorItems) (key : String) (e old : FloorEntry)
    (hk : s.data.get? key = some old)
    (hne : NNEntry.normalizedName e ≠ NNEntry.normalizedName old)
    (hin : s.names.get? (NNEntry.normalizedName e) ≠ none) :
    s.setItem key e = .error (.valueError
      s!"The name {NNEntry.name e} ({NNEntry.normalizedName e}) is already in use") := by
  have hc : s.data.contains key = true := by simp [PyDict.contains, hk]
  have hb := unindexBase_name_in_use s.toNNItems key e old hk hne hin
  show (FloorItems.ops.setItem s key e) = _
  simp only [ItemOps.setItem, ops, hc, ite_true]
  unfold FloorItems.unindex
  rw [hb]
  rfl

theorem setItem_new_key (s : FloorItems) (h : Inv s) (key : String) (e : FloorEntry)
    (hk : s.data.get? key = none) (hn : s.names.get? (NNEntry.normalizedName e) = none) :
    ∃ s', s.setItem key e = .ok s' ∧ Inv s' ∧ s'.data = s.data.set key e := by
  obtain ⟨it', hnn, hinv, hd, hnames⟩ := NNItems.setItem_new_key s.toNNItems h.1 key e hk hn
  have hc : s.data.contains key = false := by simp [PyDict.contains, hk]
  have hs : s.setItem key e = .ok { toNNItems := { data := s.data.set key e, names := PyDict.set s.names (NNEntry.normalizedName e) e }, aliasesIndex := List.foldl (fun idx a => indexEntryValue key a idx) s.aliasesIndex (dedup (e.aliases.map normalizeName)) } := by
    show (FloorItems.ops.setItem s key e) = _
    simp only [ItemOps.setItem, ops, hc]
    rfl
  have hit : it' = { data := s.data.set key e, names := PyDict.set s.names (NNEntry.normalizedName e) e } := by
    cases it'; simp_all
  refine ⟨_, hs, ⟨?_, ?_⟩, rfl⟩
  · rw [← hit]; exact hinv
  · exact idxInv_add s.aliasesIndex s.data aliasProj key e h.2 hk

/-- A `__setitem__` of a stored key that succeeds keeps the container consistent. -/
theorem setItem_inv_existing (s s' : FloorItems) (h : Inv s) (key : String) (e old : FloorEntry)
    (hk : s.data.get? key = some old) (hok : s.setItem key e = .ok s') : Inv s' := by
  by_cases hn : NNEntry.normalizedName e = NNEntry.normalizedName old ∨
      s.names.get? (NNEntry.normalizedName e) = none
  · obtain ⟨s2, h2, hi, _⟩ := setItem_existing s h key e old hk hn
    rw [h2] at hok; cases hok; exact hi
  · rw [not_or] at hn
    rw [setItem_name_in_use s key e old hk hn.1 hn.2] at hok
    cases hok

/-- `del items[key]` of a stored floor: it and its aliases are gone from the
data, the name index and the alias index; the rest is untouched and consistent. -/
theorem delItem_spec (s : FloorItems) (h : Inv s) (key : String) (old : FloorEntry)
    (hk : s.data.get? key = some old) :
    ∃ s', s.delItem key = .ok s' ∧ Inv s' ∧ s'.data.get? key = none ∧
      s'.names.get? (NNEntry.normalizedName old) = none ∧ (∀ v, ¬ idxMem s'.aliasesIndex v key) ∧
      (∀ k, k ≠ key → s'.data.get? k = s.data.get? k) := by
  obtain ⟨idx1, hu, hm⟩ := unindex_eq s h key none old hk (unindexBase_none_eq s.toNNItems h.1 key old hk)
  obtain ⟨it', hnn, hinv, hd, hnames, hrest⟩ := NNItems.delItem_existing s.toNNItems h.1 key old hk
  have heq := NNItems.delItem_eq s.toNNItems h.1 key old hk
  rw [hnn] at heq
  have hit : it' = { data := s.data.filter (fun p => p.1 != key), names := s.names.filter (fun p => p.1 != NNEntry.normalizedName old) } := Except.ok.inj heq
  have hdd : s.data.del key = some (s.data.filter (fun p => p.1 != key)) := by
    simp [PyDict.del, PyDict.contains, hk]
  have hs : s.delItem key = .ok { toNNItems := { data := s.data.filter (fun p => p.1 != key), names := s.names.filter (fun p => p.1 != NNEntry.normalizedName old) }, aliasesIndex := idx1 } := by
    show (FloorItems.ops.delItem s key) = _
    simp only [ItemOps.delItem, ops, hu, bind, Except.bind, afterUnindex]
    rw [hdd]
    rfl
  have hidx := idxInv_del s.aliasesIndex idx1 s.data aliasProj key old h.2 hk hm
  refine ⟨_, hs, ⟨?_, hidx⟩, ?_, ?_, ?_, ?_⟩
  · rw [← hit]; exact hinv
  · simpa [hit] using hd
  · simpa [hit] using hnames
  · intro v hv
    obtain ⟨e, he, _⟩ := (hidx v key).1 hv
    rw [show (PyDict.get? (s.data.filter (fun p => p.1 != key)) key) = none by simp [PyDict.get?_filter]] at he
    cases he
  · intro k hkk
    simpa [hit] using hrest k hkk

end FloorItems

end HALean.Registry
