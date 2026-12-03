/-
  Entity id generation (`async_get_available_entity_id`).

  * `getAvailableEntityId_domain_too_long`: a domain longer than 64 raises
    `MaxLengthExceeded(domain, "domain", 64)`.
  * `getAvailableEntityId_ok_spec`: **the id it returns is neither registered, nor
    in the state machine, nor reserved**, unless it is the entity's own
    `current_entity_id` (which may be taken by that very entity).
  * `getAvailableEntityId_free`: when `domain.slug` is free it is returned
    unchanged, with no `_2` suffix.
  * `getAvailableEntityId_valid`: **the id is a valid entity id** (it passes
    `valid_entity_id`), for a valid domain and a non-empty object id, as long as
    `domain.slug` leaves room for the suffix inside the 255 characters.
    Without that room upstream cuts the id at 255 characters, which can leave
    it ending in `_` (not valid); the hypothesis excludes that.
-/
import PROOF.HALeanProofs.EntityRegistry.RegistrySpec

open HALean.Core HALean.Automation HALean.EntityRegistry.Registry

namespace HALean.EntityRegistry

/-! ## the loop -/

theorem entityIdAvailable_true (env : Env) (r : Registry) (eid : String)
    (h : entityIdAvailable env r eid = .ok true) :
    r.entities.contains eid = false ∧ env.statesTaken.contains (lowerAscii eid) = false := by
  unfold entityIdAvailable at h
  by_cases hc : r.entities.contains eid = true
  · simp [hc, pure, Except.pure] at h
  · have hc' : r.entities.contains eid = false := by simpa using hc
    simp only [hc', Bool.false_eq_true, ↓reduceIte] at h
    by_cases ha : isAsciiStr eid = true
    · simp [ha, pure, Except.pure] at h
      exact ⟨hc', by simpa using h⟩
    · simp [ha] at h

/-- What the `while` leaves true when it stops. -/
theorem availLoop_ok (env : Env) (r : Registry) (preferred : String) (current : Option String)
    (reserved : Option (List String)) :
    ∀ fuel tries test res, availLoop env r preferred current reserved fuel tries test = .ok res →
      ∃ av, entityIdAvailable env r res = .ok av ∧ (av = true ∨ current = some res) ∧
        (reserved.any (·.contains res)) = false := by
  intro fuel
  induction fuel with
  | zero => intro tries test res h; simp [availLoop] at h
  | succ f ih =>
    intro tries test res h
    unfold availLoop at h
    cases hav : entityIdAvailable env r test with
    | error e => simp [hav] at h; cases h
    | ok av =>
      simp only [hav, bind, Except.bind, pure, Except.pure] at h
      by_cases hb : ((!av && some test != current) || reserved.any (·.contains test)) = true
      · simp only [hb, ↓reduceIte] at h
        exact ih _ _ _ h
      · have hb' : ((!av && some test != current) || reserved.any (·.contains test)) = false := by
          simpa using hb
        simp only [hb', Bool.false_eq_true, ↓reduceIte] at h
        cases h
        refine ⟨av, hav, ?_, ?_⟩
        · simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false'] at hb'
          rcases hb'.1 with h1 | h1
          · left; simpa using h1
          · right
            exact (by simpa using h1 : some test = current).symm
        · simp only [Bool.or_eq_false_iff] at hb'
          exact hb'.2

/-- **A free `domain.slug` is returned as it is.** -/
theorem availLoop_free (env : Env) (r : Registry) (preferred : String) (current : Option String)
    (reserved : Option (List String)) (fuel tries : Nat) (test : String)
    (hav : entityIdAvailable env r test = .ok true)
    (hres : (reserved.any (·.contains test)) = false) :
    availLoop env r preferred current reserved (fuel + 1) tries test = .ok test := by
  have hres' : reserved.any (fun x => decide (test ∈ x)) = false := by simpa using hres
  unfold availLoop
  simp [hav, hres', bind, Except.bind, pure, Except.pure]

theorem getAvailableEntityId_domain_too_long (env : Env) (r : Registry)
    (domain sugg : String) (cur : Option String) (res : Option (List String))
    (h : domain.length > 64) :
    getAvailableEntityId env r domain sugg cur res =
      .error (.maxLengthExceeded domain "domain" 64) := by
  unfold getAvailableEntityId
  simp [MAX_LENGTH_STATE_DOMAIN, h, bind, Except.bind]
  rfl

/-- **The id `async_get_available_entity_id` returns is not already in use.** It is not
registered and not in the state machine (nor reserved there), and not in
`reserved_entity_ids`, except that it may be `current_entity_id`. -/
theorem getAvailableEntityId_ok_spec (env : Env) (r : Registry) (domain sugg : String)
    (cur : Option String) (reserved : Option (List String)) (res : String)
    (h : getAvailableEntityId env r domain sugg cur reserved = .ok res) :
    ((r.entities.contains res = false ∧ env.statesTaken.contains (lowerAscii res) = false) ∨
      cur = some res) ∧ (reserved.any (·.contains res)) = false := by
  unfold getAvailableEntityId at h
  by_cases hl : domain.length > MAX_LENGTH_STATE_DOMAIN
  · simp [hl, bind, Except.bind] at h
  · simp only [hl, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
    cases hs : slugify? sugg with
    | none => simp [hs] at h
    | some slug =>
      simp only [hs] at h
      obtain ⟨av, hav, hav2, hres⟩ := availLoop_ok _ _ _ _ _ _ _ _ _ h
      refine ⟨?_, hres⟩
      rcases hav2 with rfl | hc
      · exact .inl (entityIdAvailable_true env r res hav)
      · exact .inr hc

/-- **A free id gets no suffix.** If `domain.slug` (cut to 255 characters) is free,
`async_get_available_entity_id` returns it. -/
theorem getAvailableEntityId_free (env : Env) (r : Registry) (domain sugg slug : String)
    (cur : Option String) (reserved : Option (List String))
    (hl : ¬ domain.length > MAX_LENGTH_STATE_DOMAIN) (hs : slugify? sugg = some slug)
    (hav : entityIdAvailable env r
      (String.ofList (s!"{domain}.{slug}".toList.take MAX_LENGTH_STATE_ENTITY_ID)) = .ok true)
    (hres : (reserved.any (·.contains
      (String.ofList (s!"{domain}.{slug}".toList.take MAX_LENGTH_STATE_ENTITY_ID)))) = false) :
    getAvailableEntityId env r domain sugg cur reserved =
      .ok (String.ofList (s!"{domain}.{slug}".toList.take MAX_LENGTH_STATE_ENTITY_ID)) := by
  unfold getAvailableEntityId
  simp only [hl, ↓reduceIte, hs, bind, Except.bind, pure, Except.pure]
  exact availLoop_free _ _ _ _ _ _ _ _ hav hres

/-! ## validity -/

theorem hasDU_append_cons (x y : List Char) (c : Char)
    (hxc : ¬ (x.getLast? = some '_' ∧ c = '_')) (hcy : ¬ (c = '_' ∧ y.head? = some '_')) :
    hasDoubleUnderscore (x ++ c :: y) = (hasDoubleUnderscore x || hasDoubleUnderscore y) := by
  induction x with
  | nil =>
    rw [List.nil_append, hasDoubleUnderscore_cons]
    have : (c == '_' && y.head? == some '_') = false := by
      by_cases h1 : c = '_'
      · have : y.head? ≠ some '_' := fun h => hcy ⟨h1, h⟩
        simp [h1, this]
      · simp [h1]
    simp [this, hasDoubleUnderscore]
  | cons a x ih =>
    rw [List.cons_append, hasDoubleUnderscore_cons, hasDoubleUnderscore_cons a x]
    cases hx : x with
    | nil =>
      subst hx
      have hac : ¬ (a = '_' ∧ c = '_') := by
        intro h; exact hxc ⟨by simp [h.1], h.2⟩
      have : (a == '_' && (([] : List Char) ++ c :: y).head? == some '_') = false := by
        by_cases h1 : a = '_'
        · have : c ≠ '_' := fun h => hac ⟨h1, h⟩
          simp [h1, this]
        · simp [h1]
      have ih' := ih (by simp)
      simp only [List.nil_append] at this ih' ⊢
      rw [this, ih']
      simp [hasDoubleUnderscore]
    | cons b x' =>
      subst hx
      have hlast : (b :: x').getLast? = (a :: b :: x').getLast? := by simp
      have ih' := ih (by rw [hlast]; exact hxc)
      rw [ih']
      simp [Bool.or_assoc]

theorem slugRe_of_valid {cs : List Char} (h : ValidSlug cs) : SlugRe cs := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  refine ⟨h1, fun c hc => ?_, h3, h4⟩
  rcases h2 c hc with h | h | h
  · simp [isSlugChar, h]
  · simp [isSlugChar, h.1, h.2]
  · simp [isSlugChar, h]

theorem hasDU_false_of_valid {cs : List Char} (h : ValidSlug cs) : hasDoubleUnderscore cs = false := by
  cases hd : hasDoubleUnderscore cs
  · rfl
  · exact absurd ((hasDoubleUnderscore_iff cs).mp hd) h.2.2.2.2

theorem slugify_valid (s slug : String) (hs : slugify? s = some slug) (he : s ≠ "") :
    ValidSlug slug.toList := by
  have hne : slugify? s ≠ none := by rw [hs]; simp
  rw [slugify?_of_ne hne he] at hs
  simp only [Option.some.injEq] at hs
  subst hs
  split
  · have hu : slugifyChars "unknown".toList = "unknown".toList := by decide
    exact hu ▸ slugifyChars_valid _ (by rw [hu]; decide)
  · rename_i hne'
    rw [String.toList_ofList]
    exact slugifyChars_valid _ (by simpa using hne')

theorem validEntityId_of_parts (d o : List Char) (hd : SlugRe d) (hdu : hasDoubleUnderscore d = false)
    (ho : SlugRe o) (hou : hasDoubleUnderscore o = false) :
    validEntityId (String.ofList (d ++ '.' :: o)) = true := by
  have hdu' : hasDoubleUnderscore (d ++ '.' :: o) = false := by
    rw [hasDU_append_cons d o '.' (by simp) (by simp), hdu, hou]; rfl
  have hnl : (d ++ '.' :: o).getLast? ≠ some '\n' := by
    intro h
    have := List.mem_of_getLast? h
    simp only [List.mem_append, List.mem_cons] at this
    rcases this with h1 | h1 | h1
    · exact slug_no_nl hd h1
    · cases h1
    · exact slug_no_nl ho h1
  unfold validEntityId
  rw [String.toList_ofList]
  have : ((d ++ '.' :: o).getLast? == some '\n') = false := by simpa using hnl
  simp only [this, Bool.false_eq_true, ↓reduceIte]
  rw [entityIdBody_iff]
  refine ⟨fun hl => ?_, d, o, rfl, hd, ho⟩
  have := (hasDU_iff_later hd ho).mpr hl
  rw [hdu'] at this; cases this

theorem toString_length_le (n : Nat) (h : n < 10 ^ 19) : (toString n).length ≤ 19 := by
  rw [Nat.toString_eq_ofList_toDigits, String.length_ofList]
  exact (Nat.length_toDigits_le_iff (by decide) (by decide)).mpr h

/-- The suffixed candidates of the loop are valid ids when `preferred` is. -/
theorem suffixed_valid (d o : List Char) (hd : SlugRe d) (hdu : hasDoubleUnderscore d = false)
    (ho : SlugRe o) (hou : hasDoubleUnderscore o = false) (tries : Nat) (ht : tries < 10 ^ 19)
    (hlen : (d ++ '.' :: o).length + 21 ≤ 255) :
    validEntityId (String.ofList ((d ++ '.' :: o).take
      (MAX_LENGTH_STATE_ENTITY_ID - ((toString tries).length + 1))) ++ s!"_{tries}") = true := by
  have hl := toString_length_le tries ht
  have htake : (d ++ '.' :: o).take (MAX_LENGTH_STATE_ENTITY_ID - ((toString tries).length + 1)) =
      d ++ '.' :: o := by
    apply List.take_of_length_le
    simp only [MAX_LENGTH_STATE_ENTITY_ID]
    omega
  rw [htake]
  have hdig : ∀ c ∈ Nat.toDigits 10 tries, c.isDigit :=
    fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have hne : Nat.toDigits 10 tries ≠ [] := Nat.toDigits_ne_nil
  have h_ : toString "_" = "_" := rfl
  have h_l : "_".toList = ['_'] := rfl
  have hstr : String.ofList (d ++ '.' :: o) ++ s!"_{tries}" =
      String.ofList (d ++ '.' :: (o ++ '_' :: Nat.toDigits 10 tries)) := by
    apply String.ext_iff.mpr
    simp [String.toList_append, Nat.toString_eq_ofList_toDigits, h_, h_l]
  rw [hstr]
  have hdig_no : '_' ∉ Nat.toDigits 10 tries := Nat.underscore_not_in_toDigits
  have hdu_dig : hasDoubleUnderscore (Nat.toDigits 10 tries) = false := by
    cases hh : hasDoubleUnderscore (Nat.toDigits 10 tries)
    · rfl
    · obtain ⟨a, b, hab⟩ := (hasDoubleUnderscore_iff _).mp hh
      exact absurd (by rw [hab]; simp) hdig_no
  have hlast : (o ++ '_' :: Nat.toDigits 10 tries).getLast? = (Nat.toDigits 10 tries).getLast? := by
    cases hdg : Nat.toDigits 10 tries with
    | nil => exact absurd hdg hne
    | cons x xs => simp [List.getLast?_append, List.getLast?_cons]
  apply validEntityId_of_parts d _ hd hdu
  · refine ⟨by simp, fun c hc => ?_, ?_, ?_⟩
    · simp only [List.mem_append, List.mem_cons] at hc
      rcases hc with h | rfl | h
      · exact ho.2.1 c h
      · simp [isSlugChar]
      · simp [isSlugChar, hdig c h]
    · cases o with
      | nil => exact absurd rfl ho.1
      | cons x o'' => simpa using ho.2.2.1
    · rw [hlast]
      intro hh
      have hm := List.mem_of_getLast? hh
      have := hdig _ hm
      simp at this
  · rw [hasDU_append_cons o _ '_' (fun h => ho.2.2.2 h.1) (fun h => ?_), hou, hdu_dig]
    · rfl
    · have hm := List.mem_of_head? h.2
      exact hdig_no (by simpa using hm)

theorem availLoop_valid (env : Env) (r : Registry) (preferred : String) (d o : List Char)
    (current : Option String) (reserved : Option (List String))
    (hp : preferred.toList = d ++ '.' :: o) (hd : SlugRe d) (hdu : hasDoubleUnderscore d = false)
    (ho : SlugRe o) (hou : hasDoubleUnderscore o = false)
    (hlen : (d ++ '.' :: o).length + 21 ≤ 255) :
    ∀ fuel tries test res, validEntityId test = true → tries + fuel < 10 ^ 19 →
      availLoop env r preferred current reserved fuel tries test = .ok res →
      validEntityId res = true := by
  intro fuel
  induction fuel with
  | zero => intro tries test res _ _ h; simp [availLoop] at h
  | succ f ih =>
    intro tries test res hv ht h
    unfold availLoop at h
    cases hav : entityIdAvailable env r test with
    | error e => simp [hav] at h; cases h
    | ok av =>
      simp only [hav, bind, Except.bind, pure, Except.pure] at h
      by_cases hb : ((!av && some test != current) || reserved.any (·.contains test)) = true
      · simp only [hb, ↓reduceIte] at h
        refine ih _ _ _ ?_ (by omega) h
        rw [hp]
        exact suffixed_valid d o hd hdu ho hou (tries + 1) (by omega) hlen
      · have hb' : ((!av && some test != current) || reserved.any (·.contains test)) = false := by
          simpa using hb
        simp only [hb', Bool.false_eq_true, ↓reduceIte] at h
        cases h
        exact hv

/-- **The id `async_get_available_entity_id` returns is a valid entity id**, for a valid
domain (no newline) and a non-empty object id, when `domain.slug` leaves room for
the suffix (21 characters) inside `MAX_LENGTH_STATE_ENTITY_ID`; the number of ids
that could be taken is below `10 ^ 19`. Without the room, upstream cuts the id
at 255 characters, and the cut can leave a trailing `_`. -/
theorem getAvailableEntityId_valid (env : Env) (r : Registry) (domain sugg : String)
    (cur : Option String) (reserved : Option (List String)) (res : String)
    (hd : SlugRe domain.toList) (hdu : hasDoubleUnderscore domain.toList = false) (hs : sugg ≠ "")
    (hlen : ∀ slug, slugify? sugg = some slug → domain.length + slug.length + 22 ≤ 255)
    (hfuel : r.entities.data.length + env.statesTaken.length + (reserved.getD []).length + 3
      < 10 ^ 19)
    (h : getAvailableEntityId env r domain sugg cur reserved = .ok res) :
    validEntityId res = true := by
  unfold getAvailableEntityId at h
  by_cases hl : domain.length > MAX_LENGTH_STATE_DOMAIN
  · simp [hl, bind, Except.bind] at h
  · simp only [hl, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
    cases hsl : slugify? sugg with
    | none => simp [hsl] at h
    | some slug =>
      simp only [hsl] at h
      have hv := slugify_valid sugg slug hsl hs
      have hlen' := hlen slug hsl
      have hpref : s!"{domain}.{slug}".toList = domain.toList ++ '.' :: slug.toList := by
        simp [String.toList_append]
        rfl
      have hplen : (domain.toList ++ '.' :: slug.toList).length + 21 ≤ 255 := by
        simp only [List.length_append, List.length_cons, String.length_toList] at *
        omega
      refine availLoop_valid env r _ domain.toList slug.toList cur reserved hpref hd hdu
        (slugRe_of_valid hv) (hasDU_false_of_valid hv) hplen _ 1 _ res ?_ (by omega) h
      rw [hpref, List.take_of_length_le (by simp only [MAX_LENGTH_STATE_ENTITY_ID]; omega)]
      exact validEntityId_of_parts _ _ hd hdu (slugRe_of_valid hv) (hasDU_false_of_valid hv)

end HALean.EntityRegistry
