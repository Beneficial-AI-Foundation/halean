/-
  Second spec review: a valid call reaches its handler, the registry frame, and the schema
  runner of `async_call`.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.Core.ServiceRegistryProofs
import PROOF.HALeanProofs.Core.ServiceRegistrySpec

namespace HALean.Core
open HALean.Template

theorem assocGet?_map_set_ne {α} (xs : List (String × α)) (k k' : String) (v : α) (h : k' ≠ k) :
    assocGet? (xs.map fun p => if p.1 == k then (k, v) else p) k' = assocGet? xs k' := by
  have hkk : (k == k') = false := by simpa using fun e : k = k' => h e.symm
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    unfold assocGet? at ih ⊢
    cases hp : (p.1 == k)
    · simp only [List.map_cons, List.find?_cons, hp, Bool.false_eq_true, ite_false]
      cases p.1 == k' <;> simp_all
    · have hpk' : (p.1 == k') = false := by rw [beq_iff_eq.mp hp]; exact hkk
      simp only [List.map_cons, List.find?_cons, hp, ite_true, hkk, hpk']
      exact ih

theorem assocGet?_assocSet_ne {α} (xs : List (String × α)) (k k' : String) (v : α) (h : k' ≠ k) :
    assocGet? (assocSet xs k v) k' = assocGet? xs k' := by
  have hkk : (k == k') = false := by simpa using fun e : k = k' => h e.symm
  unfold assocSet
  split
  · exact assocGet?_map_set_ne xs k k' v h
  · unfold assocGet?
    rw [List.find?_append]
    simp [hkk]

theorem assocGet?_assocErase_ne {α} (xs : List (String × α)) (k k' : String) (h : k' ≠ k) :
    assocGet? (assocErase xs k) k' = assocGet? xs k' := by
  unfold assocErase assocGet?
  have : ∀ ys : List (String × α), (ys.filter (·.1 != k)).find? (·.1 == k') = ys.find? (·.1 == k') := by
    intro ys
    induction ys with
    | nil => rfl
    | cons p ps ih =>
      by_cases hp : p.1 = k
      · have h1 : (p.1 != k) = false := by simp [hp]
        have h2 : (p.1 == k') = false := by simpa [hp] using fun e : k = k' => h e.symm
        rw [List.filter_cons_of_neg (by simp [h1]), List.find?_cons_of_neg (by simp [h2])]
        exact ih
      · have h1 : (p.1 != k) = true := by simpa using hp
        rw [List.filter_cons_of_pos (by simp [h1]), List.find?_cons, List.find?_cons, ih]
  rw [this]

theorem mem_assocErase_of_ne {α} {xs : List (String × α)} {k k' : String} {v : α}
    (h : (k', v) ∈ xs) (hne : k' ≠ k) : (k', v) ∈ assocErase xs k := by
  unfold assocErase
  exact List.mem_filter.mpr ⟨h, by simpa using hne⟩

theorem assocGet?_assocErase_self {α} (xs : List (String × α)) (k : String) :
    assocGet? (assocErase xs k) k = none :=
  assocGet?_none_of_not_any (any_assocErase xs k)


/-- The three `return_response` rules, stated on the call and the service, are exactly what
`responseCheck` lets through. -/
theorem responseCheck_none (a : CallArgs) (sr : SupportsResponse)
    (hb : a.returnResponse = true → a.blocking = true)
    (hn : a.returnResponse = true → sr ≠ .none)
    (ho : sr = .only → a.returnResponse = true) : responseCheck a sr = none := by
  unfold responseCheck
  cases hr : a.returnResponse
  · cases sr <;> simp_all
  · have h1 := hb hr
    have h2 := hn hr
    cases sr <;> simp_all

theorem call_valid_reaches_handler : (HALeanSpec.call_valid_reaches_handler) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hwf a now svc hl hb hn ho hsch
    have hrc := responseCheck_none a svc.supportsResponse hb hn ho
    have hf := find_some r hwf a svc hl
    have hp : r.prepareCall a (a.context.getD Registry.freshContext) =
        .ok { domain := a.domain.toLower, service := a.service.toLower, svc := svc,
              serviceData := mergeTarget (a.data.getD []) a.target,
              call := HALeanSpec.callOf a } := by
      simp [Registry.prepareCall, hf, hrc, hsch, HALeanSpec.callOf]
    simp [Registry.asyncCall, hp, PreparedCall.event]
  · intro a c res hb; simp [finishCall, hb]
  · intro a c e hb; simp [finishCall, hb]
  · intro a c v hb hr; simp [finishCall, hb, hr]
  · intro a c kvs hb hr; simp [finishCall, hb, hr]

theorem lookup_register_self (r : Registry) (d s : String) (svc : Service) (now : Millis) :
    (r.register d s svc now).1.lookup d.toLower s.toLower = some svc := by
  unfold Registry.register Registry.lookup
  cases h : assocGet? r d.toLower with
  | some svcs =>
    simp only [h, assocGet?_assocSet, Option.bind_some, assocGet?_assocSet]
  | none =>
    simp only [h, assocGet?_assocSet, Option.bind_some]
    simp [assocGet?]

theorem lookup_register_other (r : Registry) (d s d' s' : String) (svc : Service) (now : Millis)
    (hne : (d'.toLower, s'.toLower) ≠ (d.toLower, s.toLower)) :
    (r.register d s svc now).1.lookup d'.toLower s'.toLower = r.lookup d'.toLower s'.toLower := by
  unfold Registry.register Registry.lookup
  by_cases hd : d'.toLower = d.toLower
  · have hs : s'.toLower ≠ s.toLower := fun e => hne (by rw [hd, e])
    rw [hd]
    cases h : assocGet? r d.toLower with
    | some svcs =>
      simp only [h, assocGet?_assocSet, Option.bind_some, assocGet?_assocSet_ne _ _ _ _ hs]
    | none =>
      simp only [h, assocGet?_assocSet, Option.bind_some, Option.bind_none]
      have : s'.toLower ≠ s.toLower := hs
      simp [assocGet?, Ne.symm this]
  · cases h : assocGet? r d.toLower with
    | some svcs =>
      simp only [h, assocGet?_assocSet_ne _ _ _ _ hd]
    | none =>
      simp only [h, assocGet?_assocSet_ne _ _ _ _ hd]

theorem lookup_remove_other (r : Registry) (d s d' s' : String) (now : Millis)
    (hne : (d'.toLower, s'.toLower) ≠ (d.toLower, s.toLower)) :
    (r.remove d s now).1.lookup d'.toLower s'.toLower = r.lookup d'.toLower s'.toLower := by
  unfold Registry.remove Registry.lookup
  by_cases hd : d'.toLower = d.toLower
  · have hs : s'.toLower ≠ s.toLower := fun e => hne (by rw [hd, e])
    rw [hd]
    cases h : assocGet? r d.toLower with
    | none => simp [h]
    | some svcs =>
      by_cases ha : svcs.any (·.1 == s.toLower) = true
      · simp only [h, ha, ite_true]
        by_cases he : (assocErase svcs s.toLower).isEmpty = true
        · simp only [he, ite_true, assocGet?_assocErase_self, Option.bind_none, Option.bind_some]
          symm
          cases hq : assocGet? svcs s'.toLower with
          | none => rfl
          | some x =>
            exfalso
            have hm := mem_assocErase_of_ne (assocGet?_some_mem hq) hs
            have : (assocErase svcs s.toLower) = [] := List.isEmpty_iff.mp he
            rw [this] at hm; cases hm
        · have he' : (assocErase svcs s.toLower).isEmpty = false := by simpa using he
          simp only [he', Bool.false_eq_true, ite_false, assocGet?_assocSet, Option.bind_some]
          rw [assocGet?_assocErase_ne _ _ _ hs]
      · simp [h, ha]
  · cases h : assocGet? r d.toLower with
    | none => simp [h]
    | some svcs =>
      by_cases ha : svcs.any (·.1 == s.toLower) = true
      · simp only [h, ha, ite_true]
        by_cases he : (assocErase svcs s.toLower).isEmpty = true
        · simp only [he, ite_true, assocGet?_assocErase_ne _ _ _ hd]
        · have he' : (assocErase svcs s.toLower).isEmpty = false := by simpa using he
          simp only [he', Bool.false_eq_true, ite_false, assocGet?_assocSet_ne _ _ _ _ hd]
      · simp [h, ha]

theorem registry_frame : (HALeanSpec.registry_frame) :=
  ⟨lookup_register_self, lookup_register_other, lookup_remove_other⟩

end HALean.Core
