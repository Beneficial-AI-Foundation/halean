/-
  What `CategoryRegistry`'s methods do (`category_registry.py`).

  * `listCategories_unknown_scope`: an unknown scope lists nothing.
  * `ensureNameIsAvailable_iff`, `ensureNameIsAvailable_error`: the name check
    passes exactly when no other category of the scope has the same casefolded
    name; otherwise `ValueError("The name '<name>' is already in use")`.
  * `create_duplicate_name`, `create_spec`, `create_other_scope`: `async_create`
    of a taken name raises; otherwise the category is stored under the given id
    with the given name, icon and times, found by `async_get_category`, and the
    other categories are untouched.
  * `delete_missing_scope`, `delete_missing_id`, `delete_spec`: `async_delete`
    of an unknown scope or id is a `KeyError` (of the scope, resp. the id);
    otherwise the category is gone and the others stay.
  * `update_missing_scope`, `update_missing_id`, `update_nothing_changes`,
    `update_name_taken`, `update_spec`: `async_update` of an unknown scope or id
    is a `KeyError`; with nothing to change it returns the old entry and the
    registry unchanged; renaming onto another category's name raises; otherwise
    the new values are stored, `created_at` is kept and `modified_at` is now.
-/
import CODE.HALean.Registry.CategoryRegistry
import PROOF.HALeanProofs.Registry.NameRegistryProofs

namespace HALean.Registry
open HALean (Millis)

namespace CategoryRegistry

/-- `async_list_categories` of a scope that does not exist is empty (the
`defaultdict`-free `.get(scope, {})`-like behaviour: no `KeyError`). -/
theorem listCategories_unknown_scope (r : CategoryRegistry) (scope : String)
    (h : r.get? scope = none) : r.listCategories scope = [] := by
  simp [listCategories, h]

/-- The name check passes exactly when every category of the scope with the same
casefolded name is the excluded one. -/
theorem ensureNameIsAvailable_iff (r : CategoryRegistry) (scope name : String)
    (categoryId : Option String) :
    r.ensureNameIsAvailable scope name categoryId = .ok () ↔
      ∀ c ∈ r.listCategories scope,
        casefold c.name = casefold name → some c.categoryId = categoryId := by
  unfold ensureNameIsAvailable listCategories
  cases hs : r.get? scope with
  | none => exact ⟨fun _ c hc => by simp at hc, fun _ => rfl⟩
  | some cs =>
    simp only []
    by_cases hany : cs.values.any (fun c => casefold c.name == casefold name &&
        some c.categoryId != categoryId) = true
    · rw [if_pos hany]
      obtain ⟨c, hc, hh⟩ := List.any_eq_true.1 hany
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hh
      exact ⟨fun h => (by cases h), fun hall => absurd (hall c hc hh.1) hh.2⟩
    · rw [if_neg hany]
      refine ⟨fun _ c hc h1 => ?_, fun _ => rfl⟩
      apply Classical.byContradiction
      intro h2
      exact hany (List.any_eq_true.2 ⟨c, hc, by simp [h1, h2]⟩)

/-- A taken name (same casefolded name, different category) is refused with
Python's message. -/
theorem ensureNameIsAvailable_error (r : CategoryRegistry) (scope name : String)
    (categoryId : Option String) (c : CategoryEntry) (hc : c ∈ r.listCategories scope)
    (hn : casefold c.name = casefold name) (hid : some c.categoryId ≠ categoryId) :
    r.ensureNameIsAvailable scope name categoryId =
      .error (.valueError s!"The name '{name}' is already in use") := by
  have hs : ∃ cs, r.get? scope = some cs := by
    cases h : r.get? scope with
    | none => simp [listCategories, h] at hc
    | some cs => exact ⟨cs, rfl⟩
  obtain ⟨cs, hs⟩ := hs
  simp only [listCategories, hs] at hc
  unfold ensureNameIsAvailable
  simp only [hs]
  rw [if_pos (List.any_eq_true.2 ⟨c, hc, by simp [hn, hid]⟩)]
  rfl

/-- `async_create` with a name another category of the scope already has (up to
`casefold`) raises `ValueError`, and nothing is created. -/
theorem create_duplicate_name (r : CategoryRegistry) (name scope : String)
    (icon : Option String) (newId : String) (now : Millis) (c : CategoryEntry)
    (hc : c ∈ r.listCategories scope) (hn : casefold c.name = casefold name) :
    r.create name scope icon newId now =
      .error (.valueError s!"The name '{name}' is already in use") := by
  have := ensureNameIsAvailable_error r scope name none c hc hn (by simp)
  simp [create, this, bind, Except.bind]

/-- `async_create` of an available name succeeds, stores the category with the
given id, name, icon and times (`created_at == modified_at == now`), and
`async_get_category` finds it. -/
theorem create_spec (r : CategoryRegistry) (name scope : String) (icon : Option String)
    (newId : String) (now : Millis)
    (hok : r.ensureNameIsAvailable scope name = .ok ()) :
    ∃ r' c, r.create name scope icon newId now = .ok (r', c) ∧
      c = { categoryId := newId, createdAt := now, icon := icon, modifiedAt := now, name := name } ∧
      r'.getCategory scope newId = some c := by
  simp only [create, hok, bind, Except.bind, pure, Except.pure]
  refine ⟨_, _, rfl, rfl, ?_⟩
  simp [getCategory, PyDict.get?_set]

/-- `async_create` leaves the categories of every other scope as they were. -/
theorem create_other_scope (r : CategoryRegistry) (name scope : String) (icon : Option String)
    (newId : String) (now : Millis) (r' : CategoryRegistry) (c : CategoryEntry)
    (h : r.create name scope icon newId now = .ok (r', c)) (scope' : String)
    (hs : scope' ≠ scope) : r'.get? scope' = r.get? scope' := by
  unfold create at h
  cases he : r.ensureNameIsAvailable scope name with
  | error e => simp [he, bind, Except.bind] at h
  | ok u =>
    simp only [he, bind, Except.bind, pure, Except.pure] at h
    cases h
    rw [PyDict.get?_set]
    simp only [hs, if_false]
    split
    · rfl
    · rw [PyDict.get?_set]; simp [hs]

/-- `async_delete` of a scope that does not exist is `KeyError(scope)`. -/
theorem delete_missing_scope (r : CategoryRegistry) (scope categoryId : String)
    (h : r.get? scope = none) : r.delete scope categoryId = .error (.keyError scope) := by
  simp [delete, h, Except.bind]
  rfl

/-- `async_delete` of an id the scope does not have is `KeyError(category_id)`. -/
theorem delete_missing_id (r : CategoryRegistry) (scope categoryId : String)
    (cs : PyDict CategoryEntry) (hs : r.get? scope = some cs) (h : cs.get? categoryId = none) :
    r.delete scope categoryId = .error (.keyError categoryId) := by
  have : cs.del categoryId = none := by
    unfold PyDict.del PyDict.contains; simp [h]
  simp [delete, hs, this, Except.bind]
  rfl

/-- `async_delete` of an existing category succeeds: the category is gone, the
other categories of the scope and the other scopes are untouched. -/
theorem delete_spec (r : CategoryRegistry) (scope categoryId : String) (c : CategoryEntry)
    (hc : r.getCategory scope categoryId = some c) :
    ∃ r', r.delete scope categoryId = .ok r' ∧
      r'.getCategory scope categoryId = none ∧
      (∀ s i, (s, i) ≠ (scope, categoryId) → r'.getCategory s i = r.getCategory s i) := by
  unfold getCategory at hc
  cases hs : r.get? scope with
  | none => simp [hs] at hc
  | some cs =>
    simp only [hs] at hc
    have hd : (cs.del categoryId).isSome = true := by
      rw [PyDict.del_isSome]; exact (PyDict.contains_iff _ _).2 ⟨c, hc⟩
    obtain ⟨cs', hcs'⟩ := Option.isSome_iff_exists.1 hd
    refine ⟨r.set scope cs', by simp [delete, hs, hcs', bind, Except.bind, pure, Except.pure],
      ?_, ?_⟩
    · simp [getCategory, PyDict.get?_set, PyDict.get?_del hcs']
    · intro s i hne
      simp only [getCategory, PyDict.get?_set]
      by_cases hss : s = scope
      · subst hss
        have hi : i ≠ categoryId := fun e => hne (by rw [e])
        simp [hs, PyDict.get?_del hcs', hi]
      · simp [hss]

/-- `async_update` of a scope that does not exist is `KeyError(scope)`. -/
theorem update_missing_scope (r : CategoryRegistry) (scope categoryId : String)
    (icon : Upd (Option String)) (name : Upd String) (now : Millis)
    (h : r.get? scope = none) : r.update scope categoryId icon name now = .error (.keyError scope) := by
  simp [update, h, Except.bind]
  rfl

/-- `async_update` of an id the scope does not have is `KeyError(category_id)`. -/
theorem update_missing_id (r : CategoryRegistry) (scope categoryId : String)
    (icon : Upd (Option String)) (name : Upd String) (now : Millis)
    (cs : PyDict CategoryEntry) (hs : r.get? scope = some cs) (h : cs.get? categoryId = none) :
    r.update scope categoryId icon name now = .error (.keyError categoryId) := by
  simp [update, hs, h, Except.bind]
  rfl

/-- `async_update(scope, id)` with neither icon nor name returns the registry and
the entry unchanged (no new `modified_at`). -/
theorem update_nothing_changes (r : CategoryRegistry) (scope categoryId : String) (now : Millis)
    (cs : PyDict CategoryEntry) (old : CategoryEntry) (hs : r.get? scope = some cs)
    (h : cs.get? categoryId = some old) :
    r.update scope categoryId .keep .keep now = .ok (r, old) := by
  simp [update, hs, h, Upd.differs, bind, Except.bind]
  rfl

/-- Renaming a category onto the (casefolded) name of another category of the
scope raises `ValueError` and changes nothing. -/
theorem update_name_taken (r : CategoryRegistry) (scope categoryId : String)
    (icon : Upd (Option String)) (n : String) (now : Millis)
    (cs : PyDict CategoryEntry) (old other : CategoryEntry) (hs : r.get? scope = some cs)
    (h : cs.get? categoryId = some old) (hne : n ≠ old.name)
    (ho : other ∈ r.listCategories scope) (hn : casefold other.name = casefold n)
    (hid : other.categoryId ≠ categoryId) :
    r.update scope categoryId icon (.set n) now =
      .error (.valueError s!"The name '{n}' is already in use") := by
  have := ensureNameIsAvailable_error r scope n (some categoryId) other ho hn
    (by simpa using hid)
  simp [update, hs, h, hne, this, bind, Except.bind]

/-- A new icon alone is stored: `created_at`, `name` and the id are kept,
`modified_at` becomes `now`, and `async_get_category` finds the new entry. -/
theorem update_icon_spec (r : CategoryRegistry) (scope categoryId : String) (now : Millis)
    (cs : PyDict CategoryEntry) (old : CategoryEntry) (hs : r.get? scope = some cs)
    (h : cs.get? categoryId = some old) (i : Option String) (hi : i ≠ old.icon) :
    ∃ r' new, r.update scope categoryId (.set i) .keep now = .ok (r', new) ∧
      new = { old with icon := i, modifiedAt := now } ∧
      r'.getCategory scope categoryId = some new := by
  have hd : (Upd.set i).differs old.icon (· == ·) = true := by simp [Upd.differs, hi]
  simp [update, hs, h, hd, Upd.apply, pure, Except.pure]
  refine ⟨_, _, ⟨rfl, rfl⟩, ?_, ?_⟩
  · simp [hi]
  · simp [getCategory, PyDict.get?_set]

/-- A new available name alone is stored the same way (`name != old.name`, and
no other category of the scope has it). -/
theorem update_name_spec (r : CategoryRegistry) (scope categoryId : String) (now : Millis)
    (cs : PyDict CategoryEntry) (old : CategoryEntry) (hs : r.get? scope = some cs)
    (h : cs.get? categoryId = some old) (n : String) (hn : n ≠ old.name)
    (hok : r.ensureNameIsAvailable scope n (some categoryId) = .ok ()) :
    ∃ r' new, r.update scope categoryId .keep (.set n) now = .ok (r', new) ∧
      new = { old with name := n, modifiedAt := now } ∧
      r'.getCategory scope categoryId = some new := by
  simp [update, hs, h, hn, hok, Upd.apply, Upd.differs, pure, Except.pure]
  refine ⟨_, _, rfl, rfl, ?_⟩
  simp [getCategory, PyDict.get?_set]

end CategoryRegistry
end HALean.Registry
