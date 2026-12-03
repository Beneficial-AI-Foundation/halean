/-
  What `EntityValues.get` computes, from its docstring-level rules: the
  config of a domain is overridden by that of every matching glob (a later
  glob over an earlier one), and all of them by the entity's own config,
  key by key.

  * `get_lookup`: for every key `k`, the value of `k` in `get(entity_id)` is
    the entity's own value if it has one, else that of the last matching glob
    that has `k`, else the domain's value. Dicts are taken to have unique keys,
    as Python's do (`Dict.WF`).
  * `get_none_of_invalid`: an id `split_entity_id` rejects raises.
  * `get_empty`: with nothing configured the result is `{}`.
  * `Dict.get?_update_wf`: `dict.update` takes the new value of every key it
    mentions and leaves the others.
-/
import CODE.HALean.Helpers.EntityValues

namespace HALean.Helpers.EntityValues
open HALean.Core HALean.Helpers.Fnmatch

/-- A dict's keys are unique. -/
def Dict.WF (d : Dict) : Prop := (d.map (·.1)).Nodup

theorem Dict.get?_set (d : Dict) (k v j : String) :
    (d.set k v).get? j = if k == j then some v else d.get? j := by
  unfold Dict.set
  induction d with
  | nil => simp [setAssoc, Dict.get?, List.find?]
  | cons p d ih =>
    by_cases hp : p.1 == k
    · have hp' : p.1 = k := by simpa using hp
      subst hp'
      by_cases hj : p.1 == j
      · have : p.1 = j := by simpa using hj
        subst this; simp [setAssoc, Dict.get?]
      · simp [setAssoc, Dict.get?, hj]
    · by_cases hj : p.1 == j
      · have : p.1 = j := by simpa using hj
        subst this
        have hk : (p.1 == k) = false := by simpa using hp
        have : (k == p.1) = false := by
          cases h : (k == p.1)
          · rfl
          · simp at h; simp [h] at hk
        simp [setAssoc, Dict.get?, hp, this]
      · simp only [setAssoc, hp, Bool.false_eq_true, ite_false, Dict.get?, List.find?_cons, hj] at ih ⊢
        exact ih

/-- A dict with unique keys: the last assignment of a key and the first
entry for it are the same. -/
theorem find_reverse_of_wf (u : Dict) (j : String) (h : Dict.WF u) :
    u.reverse.find? (·.1 == j) = u.find? (·.1 == j) := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    unfold Dict.WF at h
    rw [List.map_cons, List.nodup_cons] at h
    have ih' := ih h.2
    rw [List.reverse_cons, List.find?_append, ih']
    by_cases hj : p.1 == j
    · have : u.find? (·.1 == j) = none := by
        rw [List.find?_eq_none]
        intro x hx hx2
        apply h.1
        have : x.1 = j := by simpa using hx2
        have : p.1 = j := by simpa using hj
        rw [‹p.1 = j›, ← ‹x.1 = j›]
        exact List.mem_map_of_mem hx
      simp [this, hj]
    · simp [hj]

/-- `d.update(u)` for a dict `u`: the value of a key is `u`'s if `u` has it, else `d`'s. -/
theorem Dict.get?_update (d u : Dict) (j : String) :
    (d.update u).get? j = match u.reverse.find? (·.1 == j) with
      | some p => some p.2
      | none => d.get? j := by
  unfold Dict.update
  induction u generalizing d with
  | nil => simp
  | cons p u ih =>
    simp only [List.foldl_cons, ih, List.reverse_cons, List.find?_append, Dict.get?_set]
    cases h : u.reverse.find? (·.1 == j) with
    | some q => simp
    | none =>
      by_cases hj : p.1 = j <;> simp [hj]

theorem Dict.get?_update_wf (d u : Dict) (j : String) (h : Dict.WF u) :
    (d.update u).get? j = match u.get? j with
      | some v => some v
      | none => d.get? j := by
  rw [Dict.get?_update, find_reverse_of_wf u j h]
  simp only [Dict.get?]
  cases u.find? (·.1 == j) <;> simp

/-! ## `EntityValues.get` -/

/-- What `get` does for a glob table: the last matching glob that has the key. -/
theorem foldl_globs (gs : GlobTable) (id : List Char) (r : Dict) (j : String)
    (h : ∀ p ∈ gs, Dict.WF p.2) :
    (gs.foldl (fun acc p => if matchToks p.1 id then acc.update p.2 else acc) r).get? j =
      match gs.reverse.find? (fun p => matchToks p.1 id && (p.2.get? j).isSome) with
      | some p => p.2.get? j
      | none => r.get? j := by
  induction gs generalizing r with
  | nil => simp
  | cons g gs ih =>
    have hg := h g (by simp)
    have hgs : ∀ p ∈ gs, Dict.WF p.2 := fun p hp => h p (by simp [hp])
    rw [List.foldl_cons, ih _ hgs, List.reverse_cons, List.find?_append]
    cases hfind : gs.reverse.find? (fun p => matchToks p.1 id && (p.2.get? j).isSome) with
    | some q => simp
    | none =>
      by_cases hm : matchToks g.1 id = true
      · simp only [hm, ite_true, Dict.get?_update_wf _ _ _ hg]
        cases hv : g.2.get? j <;> simp [hm, hv]
      · simp only [hm, Bool.false_eq_true, ite_false]
        have : matchToks g.1 id = false := by simpa using hm
        simp [this]

/-- Every dict an `EntityValues` holds has unique keys. -/
def EntityValues.WF (ev : EntityValues) : Prop :=
  (∀ t ∈ ev.exact, ∀ p ∈ t, Dict.WF p.2) ∧ (∀ t ∈ ev.domain, ∀ p ∈ t, Dict.WF p.2) ∧
    (∀ t ∈ ev.glob, ∀ p ∈ t, Dict.WF p.2)

theorem Table.wf_of_get? (t : Table) (d : String) (v : Dict) (h : ∀ p ∈ t, Dict.WF p.2)
    (hg : t.get? d = some v) : Dict.WF v := by
  simp only [Table.get?, Option.map_eq_some_iff] at hg
  obtain ⟨p, hp, rfl⟩ := hg
  exact h p (List.mem_of_find?_eq_some hp)

theorem Dict.updateOpt_none (r : Dict) : Dict.updateOpt r none = r := rfl
theorem Dict.updateOpt_some (r v : Dict) : Dict.updateOpt r (some v) = r.update v := rfl

/-- `get(entity_id)[k]`, for an id with a domain and an object id: the entity's
own config wins; then the last matching glob that sets `k`; then the domain's. -/
theorem get_lookup (ev : EntityValues) (id : String) (d o : String)
    (hs : splitEntityId id = some (d, o)) (hwf : ev.WF) (k : String) :
    ∃ r, ev.get id = some r ∧ r.get? k =
      match (ev.exact.bind (·.get? id)).bind (·.get? k) with
      | some v => some v
      | none =>
        match (ev.glob.bind fun gs => gs.reverse.find? fun p =>
                matchToks p.1 id.toList && (p.2.get? k).isSome).bind (·.2.get? k) with
        | some v => some v
        | none => (ev.domain.bind (·.get? d)).bind (·.get? k) := by
  obtain ⟨hex, hdom, hgl⟩ := hwf
  have hD : (Dict.updateOpt [] (ev.domain.bind (·.get? d))).get? k =
      (ev.domain.bind (·.get? d)).bind (·.get? k) := by
    cases hv : ev.domain.bind (·.get? d) with
    | none => simp [Dict.updateOpt, Dict.get?]
    | some v =>
      obtain ⟨t, ht, htv⟩ := Option.bind_eq_some_iff.1 hv
      have hw := Table.wf_of_get? t d v (hdom t ht) htv
      show (Dict.update [] v).get? k = _
      rw [Dict.get?_update_wf _ _ _ hw]
      cases h : v.get? k <;> simp only [Option.bind_some, h] <;> rfl
  -- then the globs
  have hG : ∀ r : Dict, (applyGlobs id.toList r ev.glob).get? k =
      match (ev.glob.bind fun gs => gs.reverse.find? fun p =>
                matchToks p.1 id.toList && (p.2.get? k).isSome).bind (·.2.get? k) with
      | some v => some v
      | none => r.get? k := by
    intro r
    cases hg : ev.glob with
    | none => simp [applyGlobs]
    | some gs =>
      simp only [applyGlobs]
      rw [foldl_globs gs _ r k (hgl gs hg)]
      simp only [Option.bind_some]
      cases hf : gs.reverse.find? (fun p => matchToks p.1 id.toList && (p.2.get? k).isSome) with
      | none => rfl
      | some p =>
        have hp := List.find?_some hf
        simp only [Bool.and_eq_true] at hp
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hp.2
        simp only [hv, Option.bind_some]
  simp only [EntityValues.get, hs, Option.map_some]
  refine ⟨_, rfl, ?_⟩
  cases he : ev.exact.bind (·.get? id) with
  | none =>
    rw [Dict.updateOpt_none, hG, hD]
    simp only [Option.bind_none]
  | some v =>
    obtain ⟨t, ht, htv⟩ := Option.bind_eq_some_iff.1 he
    have hw := Table.wf_of_get? t id v (hex t ht) htv
    rw [Dict.updateOpt_some, Dict.get?_update_wf _ _ _ hw]
    cases hvk : v.get? k with
    | some w => simp only [Option.bind_some, hvk]
    | none =>
      rw [hG, hD]
      simp only [Option.bind_some, hvk]

/-- An id `split_entity_id` rejects raises `ValueError`. -/
theorem get_none_of_invalid (ev : EntityValues) (id : String) (h : splitEntityId id = none) :
    ev.get id = none := by
  simp [EntityValues.get, h]

/-- With nothing configured, `get` is `{}`. -/
theorem get_empty (id d o : String) (hs : splitEntityId id = some (d, o)) :
    (EntityValues.mk' none none none).get id = some [] := by
  simp [EntityValues.get, EntityValues.mk', hs, Dict.updateOpt, applyGlobs]

end HALean.Helpers.EntityValues
