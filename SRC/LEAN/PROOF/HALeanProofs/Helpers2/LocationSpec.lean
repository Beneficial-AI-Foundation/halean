/-
  Specifications for `HALean/Helpers2/Location.lean`.

  What `helpers/location.py` promises:
    * `get_state_coordinates` / `has_location`: a state has a location exactly
      when both `latitude` and `longitude` are `int`/`float` (bools included);
    * `closest` returns `None` for no state with a location, otherwise one of
      those states: the first whose key `distance(...) or 0` no other state
      beats;
    * `find_coordinates` tries, in order: a zone's friendly name, an unknown
      entity (the name itself), the entity's own coordinates, the zone named
      by its state, a zone friendly name in its state, a circular reference
      (`None`), a nested entity, and finally the state text.

  Distance symmetry and non-negativity are NOT stated for `closest`'s
  `distance`: Vincenty is IEEE double arithmetic through `Float.sin`, `atan2`
  etc., which Lean keeps opaque, so there is nothing to prove them from. The
  minimality theorem is therefore proved for any strict order on the keys
  (`pyMinBy_minimal`), and the Float instance is stated with the two facts
  about IEEE `<` it needs as hypotheses (irreflexive and transitive: true for
  doubles, but Lean has no lemma saying so for `Float.lt`).
-/
import CODE.HALean.Helpers2.Location

open Lean HALean.Template HALean.Core

namespace HALean.Helpers2

/-! ### `get_state_coordinates`, `has_location` -/

theorem hasLocation_iff (s : State) :
    hasLocation s = true ↔
      (∃ v, s.attributes.getObjVal? "latitude" = .ok v ∧ (pyNumberAttr v).isSome) ∧
      (∃ v, s.attributes.getObjVal? "longitude" = .ok v ∧ (pyNumberAttr v).isSome) := by
  unfold hasLocation getStateCoordinates
  cases h1 : s.attributes.getObjVal? "latitude" with
  | error e => simp
  | ok lat =>
    cases h2 : pyNumberAttr lat with
    | none => simp [h2]
    | some la =>
      cases h3 : s.attributes.getObjVal? "longitude" with
      | error e => simp [h2]
      | ok lon =>
        cases h4 : pyNumberAttr lon <;> simp [h2, h4]

/-! ### `closest` -/

section minBy
variable {α β : Type} (lt : β → β → Bool) (key : α → β)

theorem pyMinBy_eq_none (l : List α) : pyMinBy lt key l = none ↔ l = [] := by
  cases l <;> simp [pyMinBy]

private theorem foldl_mem (xs : List α) (b : α) :
    xs.foldl (fun b y => if lt (key y) (key b) then y else b) b = b ∨
    xs.foldl (fun b y => if lt (key y) (key b) then y else b) b ∈ xs := by
  induction xs generalizing b with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (if lt (key y) (key b) then y else b) with h | h
    · rw [h]
      by_cases hc : lt (key y) (key b) = true <;> simp [hc]
    · right; right; exact h

/-- `min` returns an element of the list. -/
theorem pyMinBy_mem (l : List α) (r : α) (h : pyMinBy lt key l = some r) : r ∈ l := by
  cases l with
  | nil => simp [pyMinBy] at h
  | cons x xs =>
    simp only [pyMinBy, Option.some.injEq] at h
    subst h
    rcases foldl_mem lt key xs x with h | h
    · rw [h]; simp
    · simp [h]

/-- With no strict `lt` between any two keys (all equal, or NaNs), `min`
keeps the first item. -/
theorem pyMinBy_first (x : α) (xs : List α)
    (h : ∀ a ∈ x :: xs, ∀ b ∈ x :: xs, lt (key a) (key b) = false) :
    pyMinBy lt key (x :: xs) = some x := by
  simp only [pyMinBy, Option.some.injEq]
  have : ∀ ys : List α, (∀ y ∈ ys, y ∈ xs) → ys.foldl (fun b y => if lt (key y) (key b) then y else b) x = x := by
    intro ys
    induction ys with
    | nil => intros; rfl
    | cons y ys ih =>
      intro hy
      have hyx : lt (key y) (key x) = false := h y (by simp [hy y (by simp)]) x (by simp)
      simp only [List.foldl_cons, hyx, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun z hz => hy z (by simp [hz]))
  exact this xs (fun y hy => hy)

private theorem foldl_minimal
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (hirr : ∀ a, lt a a = false) (xs : List α) :
    ∀ (done : List α) (b : α), (∀ x ∈ done, lt (key x) (key b) = false) →
      ∀ x ∈ done ++ xs,
        lt (key x) (key (xs.foldl (fun b y => if lt (key y) (key b) then y else b) b)) = false := by
  induction xs with
  | nil => intro done b hinv x hx; simpa using hinv x (by simpa using hx)
  | cons y ys ih =>
    intro done b hinv
    simp only [List.foldl_cons]
    by_cases hc : lt (key y) (key b) = true
    · simp only [hc, ↓reduceIte]
      have hinv' : ∀ x ∈ done ++ [y], lt (key x) (key y) = false := by
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · cases hh : lt (key x) (key y)
          · rfl
          · have h2 := htrans _ _ _ hh hc
            rw [hinv x hx] at h2
            exact absurd h2 (by simp)
        · subst hx; exact hirr _
      have := ih (done ++ [y]) y hinv'
      intro x hx
      apply this x
      simpa [List.append_assoc] using hx
    · have hc' : lt (key y) (key b) = false := by simpa using hc
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      have hinv' : ∀ x ∈ done ++ [y], lt (key x) (key b) = false := by
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · exact hinv x hx
        · subst hx; exact hc'
      have := ih (done ++ [y]) b hinv'
      intro x hx
      apply this x
      simpa [List.append_assoc] using hx

/-- The result of `min` is minimal: no item's key is strictly below it. Needs
`lt` to be irreflexive and transitive. -/
theorem pyMinBy_minimal
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (hirr : ∀ a, lt a a = false) (l : List α) (r : α) (h : pyMinBy lt key l = some r) :
    ∀ x ∈ l, lt (key x) (key r) = false := by
  cases l with
  | nil => simp [pyMinBy] at h
  | cons x xs =>
    simp only [pyMinBy, Option.some.injEq] at h
    subst h
    have := foldl_minimal lt key htrans hirr xs [x] x (by intro y hy; simp at hy; subst hy; exact hirr _)
    intro y hy
    exact this y (by simpa using hy)

end minBy

/-- `closest` is `None` exactly when no state has a location. -/
theorem closest_eq_none (lat lon : Float) (states : List State) :
    closest lat lon states = none ↔ ∀ s ∈ states, hasLocation s = false := by
  unfold closest
  rw [pyMinBy_eq_none]
  simp [List.filter_eq_nil_iff]

/-- `closest` returns one of the given states, and one that has a location. -/
theorem closest_mem (lat lon : Float) (states : List State) (r : State)
    (h : closest lat lon states = some r) : r ∈ states ∧ hasLocation r = true := by
  unfold closest at h
  have := pyMinBy_mem _ _ _ r h
  simpa using this

/-- No state with a location is strictly closer (by the key `distance(...) or 0`)
than the one returned, given that IEEE `<` is irreflexive and transitive (it
is; Lean has no lemma for `Float.lt`). -/
theorem closest_minimal (lat lon : Float) (states : List State) (r : State)
    (htrans : ∀ a b c : Float, a < b → b < c → a < c) (hirr : ∀ a : Float, ¬ a < a)
    (h : closest lat lon states = some r) :
    ∀ s ∈ states, hasLocation s = true → ¬ closestKey lat lon s < closestKey lat lon r := by
  intro s hs hl hlt
  have := pyMinBy_minimal (fun a b : Float => decide (a < b)) (closestKey lat lon)
    (by intro a b c h1 h2; simpa using htrans a b c (by simpa using h1) (by simpa using h2))
    (by intro a; simpa using hirr a) _ r h s (by simp [hs, hl])
  simp [hlt] at this

/-! ### `resolve_zone` -/

/-- No zone has that friendly name: `None`. -/
theorem resolveZone_none (sm : StateMachine) (n : String) (zs : List State)
    (hz : sm.asyncAll (.one "zone") = .ok zs) (h : ∀ s ∈ zs, (s.name == .str n) = false) :
    resolveZone sm n = .ok none := by
  have : zs.find? (fun s => s.name == .str n) = none := by
    rw [List.find?_eq_none]
    intro s hs; simp [h s hs]
  simp [resolveZone, hz, this, pure, Except.pure]

/-- Otherwise it is the first zone with that name, formatted. -/
theorem resolveZone_some (sm : StateMachine) (n : String) (zs : List State) (z : State)
    (hz : sm.asyncAll (.one "zone") = .ok zs) (hf : zs.find? (fun s => s.name == .str n) = some z) :
    resolveZone sm n = (locationFromAttributes z).map some := by
  simp only [resolveZone, hz, hf]
  cases locationFromAttributes z <;> rfl

/-! ### `find_coordinates` -/

section find
variable (sm : StateMachine) (fuel : Nat) (name : String) (history : List String)

/-- Neither a zone nor an entity: the name itself comes back (an address, or
coordinates already). -/
theorem find_unknown
    (h1 : resolveZone sm name = .ok none) (h2 : sm.get name = .ok none) :
    findCoordinatesAux sm (fuel + 1) name history = .ok (some name) := by
  simp [findCoordinatesAux, h1, statesGet, h2, bind, Except.bind, pure, Except.pure]

/-- An entity with a location (and no zone of that friendly name) reports its
own coordinates. -/
theorem find_hasLocation (st : State)
    (h1 : resolveZone sm name = .ok none) (h2 : sm.get name = .ok (some st))
    (h3 : hasLocation st = true) :
    findCoordinatesAux sm (fuel + 1) name history = (locationFromAttributes st).map some := by
  simp only [findCoordinatesAux, h1, statesGet, h2, h3, bind, Except.bind, pure, Except.pure,
    ite_true]
  cases locationFromAttributes st <;> rfl

/-- A circular reference: the entity's state is a name already visited (or the
entity itself): `None`. -/
theorem find_circular (st : State)
    (h1 : resolveZone sm name = .ok none) (h2 : sm.get name = .ok (some st))
    (h3 : hasLocation st = false)
    (h4 : sm.get s!"zone.{st.state}" = .ok none)
    (h5 : resolveZone sm st.state = .ok none)
    (h6 : st.state ∈ history ∨ st.state = name) :
    findCoordinatesAux sm (fuel + 1) name history = .ok none := by
  rcases h6 with h6 | h6
  · simp [findCoordinatesAux, h1, statesGet, h2, h3, h4, h5, h6, bind, Except.bind, pure, Except.pure]
  · subst h6
    simp [findCoordinatesAux, h1, statesGet, h2, h3, h4, h5, bind, Except.bind, pure, Except.pure]

/-- The state names nothing known: the state text itself comes back. -/
theorem find_stateText (st : State)
    (h1 : resolveZone sm name = .ok none) (h2 : sm.get name = .ok (some st))
    (h3 : hasLocation st = false)
    (h4 : sm.get s!"zone.{st.state}" = .ok none)
    (h5 : resolveZone sm st.state = .ok none)
    (h6 : st.state ∉ history ∧ st.state ≠ name)
    (h7 : sm.get st.state = .ok none) :
    findCoordinatesAux sm (fuel + 1) name history = .ok (some st.state) := by
  obtain ⟨h6a, h6b⟩ := h6
  simp [findCoordinatesAux, h1, statesGet, h2, h3, h4, h5, h6a, h6b, h7, bind, Except.bind, pure,
    Except.pure]

/-- The state is the id of another entity not yet visited: its coordinates are
resolved with the history extended (one fuel step spent). -/
theorem find_nested (st n : State)
    (h1 : resolveZone sm name = .ok none) (h2 : sm.get name = .ok (some st))
    (h3 : hasLocation st = false)
    (h4 : sm.get s!"zone.{st.state}" = .ok none)
    (h5 : resolveZone sm st.state = .ok none)
    (h6 : st.state ∉ history ∧ st.state ≠ name)
    (h7 : sm.get st.state = .ok (some n)) :
    findCoordinatesAux sm (fuel + 1) name history =
      findCoordinatesAux sm fuel st.state (history ++ [name]) := by
  obtain ⟨h6a, h6b⟩ := h6
  simp [findCoordinatesAux, h1, statesGet, h2, h3, h4, h5, h6a, h6b, h7, bind, Except.bind, pure,
    Except.pure]

end find

end HALean.Helpers2
