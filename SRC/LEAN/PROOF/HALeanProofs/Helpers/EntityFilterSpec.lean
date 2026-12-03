/-
  What the generated entity filters do, from the rules `entityfilter.py`
  documents for each case, proved of `Sets.filter`:

  * no filter at all includes every entity (`filter_no_filter`);
  * an entity listed in an exclude list is never included unless it is also
    listed in the include list (`explicit_exclude_not_accepted`), and without
    includes it is always excluded (`exclude_entity_only`);
  * an entity listed in the include entities is always included once the
    filter has domain or glob includes (`include_entity_wins`), or has no
    excludes (`include_entity_no_excludes`); the one place it can lose is
    case 5, where an entity in both entity lists is excluded unless an exclude
    domain or glob catches it (`case5_both_lists`);
  * with only includes (only excludes) the entity is included (excluded)
    exactly when its id, domain or a glob is in the list (`only_includes_iff`,
    `only_excludes_iff`);
  * adding to the lists only moves the filter one way (`exclude_mono`,
    `include_mono`);
  * `ValueError` from `split_entity_id` cannot happen for an id with a domain
    and an object id (`filter_isSome_of_valid`);
  * globs combine by union (`patMatches_convertGlobs`), and an empty config is
    the no-filter case (`emptyFilter_iff`).
-/
import CODE.HALean.Helpers.EntityFilter
import PROOF.HALeanProofs.Helpers.FnmatchSpec

namespace HALean.Helpers.EntityFilter
open HALean.Core HALean.Helpers.Fnmatch

/-! ## Globs -/

theorem patMatches_none (id : String) : patMatches none id = false := rfl

/-- The `|`-joined regex of a glob list matches exactly when one of the
globs does. -/
theorem patMatches_convertGlobs (gs : List String) (id : String) (h : gs ≠ []) :
    patMatches (convertGlobs (some gs)) id = true ↔ ∃ g ∈ gs, globMatch g id = true := by
  cases gs with
  | nil => exact absurd rfl h
  | cons g gs =>
    simp [convertGlobs, patMatches, globMatch]

/-- No globs (or `None`) compile to no pattern, which matches nothing. -/
theorem convertGlobs_none : convertGlobs none = none := rfl
theorem convertGlobs_nil : convertGlobs (some []) = none := rfl

/-! ## The six cases -/

theorem haveExclude_true_of_excludeE {s : Sets} {id : String} (h : id ∈ s.excludeE) :
    s.haveExclude = true := by
  have : s.excludeE ≠ [] := List.ne_nil_of_mem h
  simp [Sets.haveExclude, this]

theorem haveInclude_true_of_includeE {s : Sets} {id : String} (h : id ∈ s.includeE) :
    s.haveInclude = true := by
  have : s.includeE ≠ [] := List.ne_nil_of_mem h
  simp [Sets.haveInclude, this]

/-- Case 1: no include and no exclude: every entity (`bool(entity_id)`). -/
theorem filter_no_filter (s : Sets) (id : String) (hi : s.haveInclude = false)
    (he : s.haveExclude = false) : s.filter id = some (!id.isEmpty) := by
  simp [Sets.filter, hi, he]

/-- Case 2: only includes. Listed, or in an included domain, or matching an
included glob: in; otherwise out. -/
theorem only_includes_iff (s : Sets) (id d : String) (hi : s.haveInclude = true)
    (he : s.haveExclude = false) (hd : domainOf id = some d) :
    s.filter id = some true ↔
      (id ∈ s.includeE ∨ d ∈ s.includeD ∨ patMatches s.includeEG id = true) := by
  by_cases h : id ∈ s.includeE
  · simp [Sets.filter, hi, he, h]
  · simp [Sets.filter, hi, he, h, domainIn, hd]

/-- Case 3: only excludes. Listed, in an excluded domain, or matching an
excluded glob: out; otherwise in. -/
theorem only_excludes_iff (s : Sets) (id d : String) (hi : s.haveInclude = false)
    (he : s.haveExclude = true) (hd : domainOf id = some d) :
    s.filter id = some false ↔
      (id ∈ s.excludeE ∨ d ∈ s.excludeD ∨ patMatches s.excludeEG id = true) := by
  by_cases h : id ∈ s.excludeE
  · simp [Sets.filter, hi, he, h]
  · by_cases h2 : d ∈ s.excludeD <;> simp [Sets.filter, hi, he, h, domainIn, hd, h2]

/-- Without includes, an entity in the exclude entities is excluded. -/
theorem exclude_entity_only (s : Sets) (id : String) (hi : s.haveInclude = false)
    (h : id ∈ s.excludeE) : s.filter id = some false := by
  simp [Sets.filter, hi, haveExclude_true_of_excludeE h, h]

/-- An entity in the exclude entities and not in the include entities is
never included, whatever else the filter holds (cases 3 to 6). -/
theorem explicit_exclude_not_accepted (s : Sets) (id : String) (h : id ∈ s.excludeE)
    (hn : id ∉ s.includeE) : s.filter id ≠ some true := by
  have he := haveExclude_true_of_excludeE h
  by_cases hi : s.haveInclude = true
  · by_cases h4 : (!s.includeD.isEmpty || hasPat s.includeEG) = true
    · simp [Sets.filter, hi, he, h4, hn, h]
    · by_cases h5 : (!s.excludeD.isEmpty || hasPat s.excludeEG) = true
      · simp [Sets.filter, hi, he, h4, h5, hn, h]
      · simp [Sets.filter, hi, he, h4, h5, hn]
  · simp at hi
    simp [exclude_entity_only s id hi h]

/-- An entity in the include entities is included when the filter has domain
or glob includes (cases 2 and 4), whatever the excludes say. -/
theorem include_entity_wins (s : Sets) (id : String) (h : id ∈ s.includeE)
    (hdg : (!s.includeD.isEmpty || hasPat s.includeEG) = true) : s.filter id = some true := by
  have hi := haveInclude_true_of_includeE h
  by_cases he : s.haveExclude = true
  · simp [Sets.filter, hi, he, hdg, h]
  · simp at he
    simp [Sets.filter, hi, he, h]

/-- Without excludes, an entity in the include entities is included. -/
theorem include_entity_no_excludes (s : Sets) (id : String) (h : id ∈ s.includeE)
    (he : s.haveExclude = false) : s.filter id = some true := by
  simp [Sets.filter, haveInclude_true_of_includeE h, he, h]

/-- Case 5: the include entities are the only includes and some excludes are
domains or globs. An entity that is in both entity lists and that no exclude
domain or glob catches is excluded: the exclude list wins over the include list. -/
theorem case5_both_lists (s : Sets) (id d : String) (hd : domainOf id = some d)
    (hID : s.includeD = []) (hIG : s.includeEG = none)
    (hx : (!s.excludeD.isEmpty || hasPat s.excludeEG) = true)
    (hdx : d ∉ s.excludeD) (hgx : patMatches s.excludeEG id = false)
    (hin : id ∈ s.includeE) (hex : id ∈ s.excludeE) : s.filter id = some false := by
  have hi := haveInclude_true_of_includeE hin
  have he := haveExclude_true_of_excludeE hex
  have h4 : (!s.includeD.isEmpty || hasPat s.includeEG) = false := by simp [hID, hIG, hasPat]
  simp [Sets.filter, hi, he, h4, hx, domainIn, hd, hdx, hgx, hin, hex]

/-- A valid id (with a domain and an object id) never raises. -/
theorem filter_isSome_of_valid (s : Sets) (id : String) (h : (splitEntityId id).isSome = true) :
    (s.filter id).isSome = true := by
  have hd : (domainOf id).isSome = true := by simpa [domainOf] using h
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hd
  unfold Sets.filter
  simp only [domainIn, hd, Option.map_some]
  repeat' split
  all_goals simp

/-- With only includes, an id that is not listed and has no domain raises
`ValueError` from `split_entity_id` before the globs are tried, even if a glob
would have matched it. -/
theorem only_includes_invalid_id_raises (s : Sets) (id : String) (hi : s.haveInclude = true)
    (he : s.haveExclude = false) (hn : id ∉ s.includeE) (hd : domainOf id = none) :
    s.filter id = none := by
  simp [Sets.filter, hi, he, hn, domainIn, hd]

/-! ## Monotonicity -/

/-- Case 3 as "included": the id has a domain, and neither it, the domain nor a
glob is excluded. -/
theorem only_excludes_true_iff (s : Sets) (id : String) (hi : s.haveInclude = false)
    (he : s.haveExclude = true) :
    s.filter id = some true ↔ ∃ d, domainOf id = some d ∧
      ¬(id ∈ s.excludeE ∨ d ∈ s.excludeD ∨ patMatches s.excludeEG id = true) := by
  by_cases h : id ∈ s.excludeE
  · simp [Sets.filter, hi, he, h]
  · cases hd : domainOf id with
    | none => simp [Sets.filter, hi, he, h, domainIn, hd]
    | some d => by_cases h2 : d ∈ s.excludeD <;> simp [Sets.filter, hi, he, h, domainIn, hd, h2]

/-- Case 2 as "included". -/
theorem only_includes_true_iff (s : Sets) (id : String) (hi : s.haveInclude = true)
    (he : s.haveExclude = false) :
    s.filter id = some true ↔ id ∈ s.includeE ∨ ∃ d, domainOf id = some d ∧
      (d ∈ s.includeD ∨ patMatches s.includeEG id = true) := by
  by_cases h : id ∈ s.includeE
  · simp [Sets.filter, hi, he, h]
  · cases hd : domainOf id with
    | none => simp [Sets.filter, hi, he, h, domainIn, hd]
    | some d => by_cases h2 : d ∈ s.includeD <;> simp [Sets.filter, hi, he, h, domainIn, hd, h2]

/-- With no includes, adding an exclude entity (to a filter that already has
excludes) can only remove entities. -/
theorem exclude_mono (s : Sets) (x id : String) (hi : s.haveInclude = false)
    (he : s.haveExclude = true) :
    { s with excludeE := x :: s.excludeE }.filter id = some true → s.filter id = some true := by
  have hi' : ({ s with excludeE := x :: s.excludeE } : Sets).haveInclude = false := hi
  have he' : ({ s with excludeE := x :: s.excludeE } : Sets).haveExclude = true := by
    simp [Sets.haveExclude]
  rw [only_excludes_true_iff _ _ hi' he', only_excludes_true_iff _ _ hi he]
  rintro ⟨d, hd, hn⟩
  exact ⟨d, hd, fun h => hn (by
    rcases h with h | h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h))⟩

/-- With no excludes, adding an include entity (to a filter that already has
includes) can only add entities. -/
theorem include_mono (s : Sets) (x id : String) (hi : s.haveInclude = true)
    (he : s.haveExclude = false) :
    s.filter id = some true → { s with includeE := x :: s.includeE }.filter id = some true := by
  have hi' : ({ s with includeE := x :: s.includeE } : Sets).haveInclude = true := by
    simp [Sets.haveInclude]
  have he' : ({ s with includeE := x :: s.includeE } : Sets).haveExclude = false := he
  rw [only_includes_true_iff _ _ hi he, only_includes_true_iff _ _ hi' he']
  rintro (h | h)
  · exact Or.inl (by simp [h])
  · exact Or.inr h

/-! ## `EntityFilter` -/

/-- `explicitly_included` entities pass a filter without excludes (for an id
`split_entity_id` accepts). -/
theorem explicitlyIncluded_accepted (c : Config) (id : String) (he : c.sets.haveExclude = false)
    (hv : (domainOf id).isSome = true) (h : c.explicitlyIncluded id = true) :
    c.filter id = some true := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hv
  have hi : c.sets.haveInclude = true := by
    unfold Config.explicitlyIncluded at h
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact haveInclude_true_of_includeE (List.mem_of_elem_eq_true h)
    · cases hp : c.sets.includeEG with
      | none => simp [hp, patMatches] at h
      | some _ => simp [Sets.haveInclude, hasPat, hp]
  show c.sets.filter id = some true
  rw [only_includes_iff _ _ d hi he hd]
  unfold Config.explicitlyIncluded at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl (List.mem_of_elem_eq_true h)
  · exact Or.inr (Or.inr h)

theorem emptyFilter_iff (c : Config) :
    c.emptyFilter = true ↔ (c.sets.haveInclude = false ∧ c.sets.haveExclude = false) := by
  obtain ⟨a, b, c', d, e, f⟩ := c
  cases a <;> cases b <;> cases c' <;> cases d <;> cases e <;> cases f <;>
    simp [Config.emptyFilter, Config.sets, Sets.haveInclude, Sets.haveExclude, hasPat, convertGlobs] <;>
    (try omega)

end HALean.Helpers.EntityFilter
