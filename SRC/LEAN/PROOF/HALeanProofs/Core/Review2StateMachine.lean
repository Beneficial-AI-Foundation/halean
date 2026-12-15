/-
  Second spec review: state-machine bridges and the strengthened statements about
  `async_set_internal`, `async_set`, `async_remove`, `async_available`, `async_reserve`.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.Core.Proofs
import PROOF.HALeanProofs.Core.StateMachineSpec
open Lean HALean.Template

namespace HALean.Core.StateMachine

theorem any_of_lookup {sm : StateMachine} {eid : String} {o : State} (h : sm.lookup eid = some o) :
    sm.states.any (·.1 == eid) = true := by
  unfold lookup at h
  cases hf : sm.states.find? (·.1 == eid) with
  | none => simp [hf] at h
  | some p =>
    have := List.find?_some hf
    exact List.any_eq_true.mpr ⟨p, List.mem_of_find?_eq_some hf, this⟩

theorem set_same_only_reports_full (sm : StateMachine) (eid st : String) (attrs : Option Json)
    (ctx : Option Context) (now : Int) (o : State)
    (hold : sm.lookup eid = some o) (hst : o.state = st) (hattr : attrsEq o.attributes attrs = true) :
    ∃ (c : Context), sm.asyncSetInternal eid st attrs false ctx now
      = .ok ({ sm with states := sm.states.map (fun p => if p.1 == eid then (eid, { o with lastReported := now }) else p),
                       freshCount := if ctx.isSome then sm.freshCount else sm.freshCount + 1 },
             [.stateReported eid now o.lastReported { o with lastReported := now } c now]) := by
  have hany := any_of_lookup hold
  unfold asyncSetInternal
  cases ctx with
  | none =>
    refine ⟨sm.freshContext.1, ?_⟩
    simp [hold, hst, hattr, freshContext, setItem, hany]
    rfl
  | some c =>
    refine ⟨c, ?_⟩
    simp [hold, hst, hattr, setItem, hany]
    rfl

end HALean.Core.StateMachine

namespace HALean.Core.StateMachine

theorem State.new_fields (e st : String) (a : Option Json) (lc lr lu : Option Int) (c : Context)
    (v : Bool) (now : Int) (s : State) (h : State.new e st a lc lr lu c v now = .ok s) :
    s.entityId = e ∧ s.state = st ∧
      s.attributes = HALeanSpec.normAttrs a ∧
      s.lastChanged = lc.getD (lu.getD (lr.getD now)) ∧ s.lastUpdated = lu.getD (lr.getD now) := by
  unfold State.new at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  by_cases h1 : (v && !validEntityId e) = true
  · simp only [h1, ite_true] at h; cases h
  · simp only [h1, ite_false] at h
    by_cases h2 : (splitEntityId e).isNone = true
    · simp only [h2, ite_true] at h; cases h
    · simp only [h2, ite_false] at h; cases h; refine ⟨rfl, rfl, ?_, rfl, rfl⟩
      unfold HALeanSpec.normAttrs
      rcases a with _ | j
      · rfl
      · rcases j with _ | _ | _ | _ | _ | _ <;> rfl

/-- Like `set_cases`, for a state of at most 255 characters, with what `State.new` is given. -/
theorem set_cases2 (sm sm' : StateMachine) (eid st : String) (attrs : Option Json)
    (force : Bool) (ctx : Option Context) (now : Int) (evs : List SMEvent)
    (hlen : st.length ≤ MAX_LENGTH_STATE_STATE)
    (h : sm.asyncSetInternal eid st attrs force ctx now = .ok (sm', evs)) :
    ∃ base : StateMachine, base.states = sm.states ∧ ∃ s : State,
      sm'.states = setItem base.states eid s ∧
      ((∃ o, sm.lookup eid = some o ∧ o.state = st ∧ force = false ∧
          attrsEq o.attributes attrs = true ∧ s = { o with lastReported := now })
       ∨ ∃ a lc v c, State.new eid st a lc (some now) (some now) c v now = .ok s
          ∧ a = (match sm.lookup eid with
            | some o => if attrsEq o.attributes attrs then some o.attributes else attrs
            | none => attrs)
          ∧ lc = (match sm.lookup eid with
            | some o => if (o.state == st && !force) then some o.lastChanged else none
            | none => none)) := by
  have hn : decide (st.length > MAX_LENGTH_STATE_STATE) = false := by simpa using hlen
  unfold asyncSetInternal at h
  cases ctx <;> cases hold : sm.lookup eid <;>
    simp only [hold, bind, Except.bind, pure, Except.pure, hn, Bool.and_false, ite_false] at h
  all_goals
    split at h
  all_goals first
    | (rename_i s hnew; cases h; exact ⟨_, rfl, s, rfl, Or.inr ⟨_, _, _, _, hnew, by simp, by simp⟩⟩)
    | (rename_i hrep; cases h
       simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hrep
       exact ⟨_, rfl, _, rfl, Or.inl ⟨_, rfl, hrep.1.1, hrep.1.2, hrep.2, rfl⟩⟩)
    | (cases h; done)
    | (split at h
       · cases h
       · rename_i s hnew; cases h; exact ⟨_, rfl, s, rfl, Or.inr ⟨_, _, _, _, hnew, by simp, by simp⟩⟩)


/-- What a successful `async_set_internal` leaves under the id (for a state of at most 255
characters): the new state, and either the attributes written or the old ones, kept because
they compare equal (the old ones are a JSON object). -/
theorem set_result (sm sm' : StateMachine) (eid st : String) (attrs : Option Json)
    (force : Bool) (ctx : Option Context) (now : Int) (evs : List SMEvent)
    (hlen : st.length ≤ MAX_LENGTH_STATE_STATE)
    (hobj : ∀ o, sm.lookup eid = some o → ∃ kvs, o.attributes = .obj kvs)
    (h : sm.asyncSetInternal eid st attrs force ctx now = .ok (sm', evs)) :
    ∃ s, sm'.lookup eid = some s ∧ s.state = st ∧
      (s.attributes = HALeanSpec.normAttrs attrs ∨
        ∃ o, sm.lookup eid = some o ∧ s.attributes = o.attributes ∧
          attrsEq o.attributes attrs = true) := by
  obtain ⟨base, hb, s, hs, hcase⟩ := set_cases2 sm sm' eid st attrs force ctx now evs hlen h
  have hl : sm'.lookup eid = some s := by
    have := lookup_setItem base eid s
    rw [← this]; exact lookup_eq_of_states (by simp [hs]) eid
  refine ⟨s, hl, ?_⟩
  rcases hcase with ⟨o, ho, hst, _, hattr, rfl⟩ | ⟨a, lc, v, c, hnew, ha, _⟩
  · exact ⟨hst, Or.inr ⟨o, ho, rfl, hattr⟩⟩
  · obtain ⟨_, hs1, hs2, _, _⟩ := State.new_fields _ _ _ _ _ _ _ _ _ _ hnew
    refine ⟨hs1, ?_⟩
    rw [hs2]
    cases hlk : sm.lookup eid with
    | none => simp only [hlk] at ha; subst ha; exact Or.inl rfl
    | some o =>
      simp only [hlk] at ha
      by_cases hq : attrsEq o.attributes attrs = true
      · simp only [hq, ite_true] at ha
        subst ha
        obtain ⟨kvs, hk⟩ := hobj o hlk
        exact Or.inr ⟨o, rfl, by rw [hk]; rfl, hq⟩
      · simp only [hq, ite_false] at ha
        subst ha; exact Or.inl rfl

theorem asyncSet_bridge : HALeanSpec.asyncSet_bridge := by
  intro sm eid v attrs force ctx ts r
  unfold asyncSet
  by_cases ha : isAscii eid = true
  · have h1 : checkAscii "entity_id" eid = .ok () := (checkAscii_ok_iff _ _).mpr ha
    simp only [h1, bind, Except.bind, pure, Except.pure, ha, true_and]
    cases hp : pyStr v with
    | error e =>
      simp only [hp]
      constructor
      · intro h; cases h
      · rintro ⟨st, h, _⟩; cases h
    | ok st =>
      simp only [hp]
      by_cases hl : st.length ≤ MAX_LENGTH_STATE_STATE
      · have hv : validateState st = .ok () := (validateState_ok_iff _).mpr hl
        simp only [hv, Except.ok.injEq, hl, and_true, exists_eq_left']
        rcases attrs with _ | j
        · exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
        · rcases j with _ | _ | _ | _ | _ | _ <;> exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
      · have hv := validateState_ok_iff st
        cases hv' : validateState st with
        | ok u =>
          exact absurd ((validateState_ok_iff st).mp (by cases u; exact hv')) hl
        | error e =>
          simp only [hv']
          constructor
          · intro h; cases h
          · rintro ⟨st', h, hl', _⟩; cases h; exact absurd hl' hl
  · cases hc : checkAscii "entity_id" eid with
    | ok u => exact absurd ((checkAscii_ok_iff _ _).mp (by cases u; exact hc)) ha
    | error e =>
      simp only [hc, bind, Except.bind, ha]
      constructor
      · intro h; cases h
      · rintro ⟨h, _⟩; cases h


theorem normAttrs_idem (attrs : Option Json) :
    HALeanSpec.normAttrs (some (HALeanSpec.normAttrs attrs)) = HALeanSpec.normAttrs attrs := by
  unfold HALeanSpec.normAttrs
  rcases attrs with _ | j
  · rfl
  · rcases j with _ | _ | _ | _ | _ | _ <;> rfl

theorem mem_setItem (st : List (String × State)) (key : String) (s : State) (k : String) (x : State)
    (h : (k, x) ∈ setItem st key s) : (k, x) ∈ st ∨ x = s := by
  unfold setItem at h
  split at h
  · obtain ⟨p, hp, he⟩ := List.mem_map.mp h
    by_cases hk : (p.1 == key) = true
    · simp only [hk, ↓reduceIte] at he
      right; exact (Prod.mk.inj he).2.symm
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at he
      left; rw [← he]; exact hp
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl h
    · right; simp at h; exact h.2

theorem normAttrs_obj (a : Option Json) : ∃ kvs, HALeanSpec.normAttrs a = .obj kvs := by
  unfold HALeanSpec.normAttrs
  rcases a with _ | j
  · exact ⟨_, rfl⟩
  · rcases j with _ | _ | _ | _ | _ | kvs <;> exact ⟨_, rfl⟩

theorem lookup_mem (sm : StateMachine) (eid : String) (o : State) (h : sm.lookup eid = some o) :
    ∃ k, (k, o) ∈ sm.states := by
  unfold lookup at h
  cases hf : sm.states.find? (·.1 == eid) with
  | none => simp [hf] at h
  | some p =>
    simp [hf] at h
    subst h
    exact ⟨p.1, List.mem_of_find?_eq_some hf⟩

/-- Every machine built by the write operations stores its attributes as dicts. -/
theorem attrsObj_invariant :
    (∀ k s, (k, s) ∈ ({} : StateMachine).states → ∃ kvs, s.attributes = .obj kvs)
    ∧ (∀ (sm sm' : StateMachine) (eid : String) (v : Value) (attrs : Option Json) (force : Bool)
        (ctx : Option Context) (ts : Int) (evs : List SMEvent),
        (∀ k s, (k, s) ∈ sm.states → ∃ kvs, s.attributes = .obj kvs) →
        sm.asyncSet eid v attrs force ctx ts = .ok (sm', evs) →
        ∀ k s, (k, s) ∈ sm'.states → ∃ kvs, s.attributes = .obj kvs)
    ∧ (∀ (sm sm' : StateMachine) (eid : String) (ctx : Option Context) (now : Int) (b : Bool)
        (evs : List SMEvent),
        (∀ k s, (k, s) ∈ sm.states → ∃ kvs, s.attributes = .obj kvs) →
        sm.asyncRemove eid ctx now = .ok (b, sm', evs) →
        ∀ k s, (k, s) ∈ sm'.states → ∃ kvs, s.attributes = .obj kvs)
    ∧ (∀ (sm sm' : StateMachine) (eid : String),
        (∀ k s, (k, s) ∈ sm.states → ∃ kvs, s.attributes = .obj kvs) →
        sm.asyncReserve eid = .ok sm' →
        ∀ k s, (k, s) ∈ sm'.states → ∃ kvs, s.attributes = .obj kvs) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k s h
    exact absurd h (by simp)
  · intro sm sm' eid v attrs force ctx ts evs hobj h k s hk
    obtain ⟨hasc, st, hp, hl, hi⟩ := (asyncSet_bridge sm eid v attrs force ctx ts (sm', evs)).mp h
    obtain ⟨base, hb, s0, hs, hcase⟩ := set_cases2 sm sm' _ st _ force ctx ts evs hl hi
    rw [hs, hb] at hk
    rcases mem_setItem _ _ _ _ _ hk with hk | rfl
    · exact hobj k s hk
    · rcases hcase with ⟨o, ho, _, _, _, rfl⟩ | ⟨a, lc, v', c, hnew, _, _⟩
      · obtain ⟨k', hk'⟩ := lookup_mem sm _ o ho
        exact hobj k' o hk'
      · obtain ⟨_, _, h3, _, _⟩ := State.new_fields _ _ _ _ _ _ _ _ _ _ hnew
        rw [h3]; exact normAttrs_obj a
  · intro sm sm' eid ctx now b evs hobj h k s hk
    unfold asyncRemove at h
    simp only [bind, Except.bind] at h
    cases hc : checkAscii "entity_id" eid with
    | error e => simp [hc] at h
    | ok u =>
      simp only [hc] at h
      have hsub : ∀ k s, (k, s) ∈ delItem sm.states (lowerAscii eid) → ∃ kvs, s.attributes = .obj kvs :=
        fun k s hm => hobj k s (List.mem_filter.mp hm).1
      cases ho : sm.lookup (lowerAscii eid) with
      | none =>
        simp only [ho, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact hsub k s hk
      | some o =>
        simp only [ho, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        cases ctx <;> exact hsub k s hk
  · intro sm sm' eid hobj h k s hk
    unfold asyncReserve at h
    split at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact hobj k s hk
theorem set_then_get : (HALeanSpec.set_then_get) := by
  refine ⟨?_, attrsObj_invariant⟩
  intro sm sm' eid v st attrs force ctx ts evs hlow hobj hp h
  obtain ⟨hasc, st', hp', hl, hi⟩ := (asyncSet_bridge sm eid v attrs force ctx ts (sm', evs)).mp h
  rw [hp] at hp'; cases hp'
  rw [hlow] at hi
  have hobj' : ∀ o, sm.lookup eid = some o → ∃ kvs, o.attributes = .obj kvs := by
    intro o ho
    unfold lookup at ho
    cases hf : sm.states.find? (·.1 == eid) with
    | none => simp [hf] at ho
    | some p =>
      simp [hf] at ho
      subst ho
      have hmem := List.mem_of_find?_eq_some hf
      exact hobj p.1 p.2 hmem
  obtain ⟨s, hl1, hs, hattr⟩ := set_result sm sm' eid st (some (HALeanSpec.normAttrs attrs)) force ctx ts evs hl hobj' hi
  refine ⟨s, ?_, hs, ?_⟩
  · simp [get, checkAscii, hasc, hl1, bind, Except.bind, pure, Except.pure, Option.orElse]
  · rw [normAttrs_idem] at hattr
    exact hattr


/-- The one event of a successful `async_set_internal`: `state_reported` only for an unforced
write of the state the entity already has, otherwise `state_changed` with the old state and the
state now stored. -/
theorem asyncSetInternal_event_exact (sm sm' : StateMachine) (eid st : String) (attrs : Option Json)
    (force : Bool) (ctx : Option Context) (ts : Int) (evs : List SMEvent)
    (h : sm.asyncSetInternal eid st attrs force ctx ts = .ok (sm', evs)) :
    ∃ ev, evs = [ev] ∧
      ((ev.eventType = EVENT_STATE_REPORTED ∧ force = false ∧
          ∃ o, sm.lookup eid = some o ∧ o.state = st) ∨
       (∃ c s, ev = .stateChanged eid (sm.lookup eid) (some s) c ts ∧ sm'.lookup eid = some s)) := by
  unfold asyncSetInternal at h
  cases ctx <;> cases hold : sm.lookup eid <;>
    simp only [hold, bind, Except.bind, pure, Except.pure] at h
  all_goals
    split at h
  all_goals first
    | (cases h; done)
    | (rename_i s hnew; cases h; exact ⟨_, rfl, Or.inr ⟨_, s, rfl, lookup_setItem _ _ _⟩⟩)
    | (rename_i hrep; cases h
       simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hrep
       exact ⟨_, rfl, Or.inl ⟨rfl, hrep.1.2, _, rfl, hrep.1.1⟩⟩)
    | (split at h
       · cases h
       · rename_i s hnew; cases h; exact ⟨_, rfl, Or.inr ⟨_, s, rfl, lookup_setItem _ _ _⟩⟩)

theorem set_fires_its_event : (HALeanSpec.set_fires_its_event) := by
  intro sm sm' eid v attrs force ctx ts evs h
  obtain ⟨hasc, st, hp, hl, hi⟩ := (asyncSet_bridge sm eid v attrs force ctx ts (sm', evs)).mp h
  obtain ⟨ev, he, ht, hc1, hc2, _⟩ := asyncSetInternal_events _ _ _ _ _ _ _ _ _ hi
  obtain ⟨ev', he', hcase⟩ := asyncSetInternal_event_exact _ _ _ _ _ _ _ _ _ hi
  have hev : ev' = ev := by
    rw [he] at he'; injection he' with h1; exact h1.symm
  subst hev
  refine ⟨ev', he, ht, hc1, hc2, ?_⟩
  rcases hcase with ⟨h1, h2, o, ho, hst⟩ | hch
  · exact Or.inl ⟨h1, h2, o, st, hp, ho, hst⟩
  · exact Or.inr hch

theorem force_changes : (HALeanSpec.force_changes) := by
  intro sm sm' eid v attrs ctx ts evs h
  obtain ⟨hasc, st, hp, hl, hi⟩ := (asyncSet_bridge sm eid v attrs true ctx ts (sm', evs)).mp h
  obtain ⟨ev, he, _⟩ := asyncSetInternal_events _ _ _ _ _ _ _ _ _ hi
  refine ⟨⟨ev, he, asyncSetInternal_force_changed _ _ _ _ _ _ _ _ hi ev (by rw [he]; exact List.mem_cons_self ..)⟩, ?_⟩
  obtain ⟨base, hb, s, hs, hcase⟩ := set_cases2 sm sm' _ st _ true ctx ts evs hl hi
  have hl1 : sm'.lookup (lowerAscii eid) = some s := by
    have := lookup_setItem base (lowerAscii eid) s
    rw [← this]; exact lookup_eq_of_states (by simp [hs]) _
  refine ⟨s, hl1, ?_⟩
  rcases hcase with ⟨o, _, _, hf, _⟩ | ⟨a, lc, v', c, hnew, _, hlc⟩
  · cases hf
  · obtain ⟨_, _, _, h4, h5⟩ := State.new_fields _ _ _ _ _ _ _ _ _ _ hnew
    have hlc' : lc = none := by
      rw [hlc]; cases sm.lookup (lowerAscii eid) <;> simp
    subst hlc'
    simp at h4 h5
    exact ⟨h4, h5⟩

theorem remove_succeeds : (HALeanSpec.remove_succeeds) := by
  intro sm eid ctx now hasc
  have h1 : checkAscii "entity_id" eid = .ok () := (checkAscii_ok_iff _ _).mpr hasc
  unfold asyncRemove
  simp only [h1, bind, Except.bind, pure, Except.pure]
  cases sm.lookup (lowerAscii eid) with
  | none => exact ⟨_, rfl⟩
  | some o => cases ctx <;> exact ⟨_, rfl⟩

theorem reserve_available_exact : (HALeanSpec.reserve_available_exact) := by
  intro sm eid hasc hlow
  have h1 : checkAscii "entity_id" eid = .ok () := (checkAscii_ok_iff _ _).mpr hasc
  have hav : sm.asyncAvailable eid = .ok ((sm.lookup eid).isNone && !sm.reservations.contains eid) := by
    simp [asyncAvailable, h1, hlow, bind, Except.bind, pure, Except.pure]
  refine ⟨hav, ?_, ?_⟩
  · rw [hav]
    unfold asyncReserve
    have hb : ((sm.lookup eid).isNone && !sm.reservations.contains eid) =
        !((sm.lookup eid).isSome || sm.reservations.contains eid) := by
      cases sm.lookup eid <;> simp
    rw [hb]
    cases hc : ((sm.lookup eid).isSome || sm.reservations.contains eid) with
    | true =>
      simp [throw, throwThe, MonadExceptOf.throw]
    | false =>
      simp [pure, Except.pure]
  · intro sm' h
    unfold asyncReserve at h
    split at h
    · cases h
    · cases h; simp


theorem entry_ids (sm : StateMachine) (d : String) (h : HALean.Core.isAscii d = true) :
    sm.asyncEntityIds (.one d) = .ok (sm.domainEntityIds (lowerAscii d)) ∧
    sm.asyncAll (.one d) = .ok (sm.domainStates (lowerAscii d)) := by
  have h1 : checkAscii "domain" d = .ok () := (checkAscii_ok_iff _ _).mpr h
  constructor <;> simp [asyncEntityIds, asyncAll, h1, bind, Except.bind, pure, Except.pure]

theorem keys_setItem_order (st : List (String × State)) (k : String) (v : State) :
    (setItem st k v).map (·.1) = if k ∈ st.map (·.1) then st.map (·.1) else st.map (·.1) ++ [k] := by
  unfold setItem
  by_cases h : st.any (·.1 == k) = true
  · have hk : k ∈ st.map (·.1) := by
      obtain ⟨p, hp, hpk⟩ := List.any_eq_true.mp h
      exact List.mem_map.mpr ⟨p, hp, beq_iff_eq.mp hpk⟩
    simp only [h, ite_true, hk, List.map_map]
    have : ((·.1) ∘ fun p : String × State => if p.1 == k then (k, v) else p) = (·.1) := by
      funext p; by_cases hp : p.1 = k <;> simp [hp]
    rw [this]
  · have hk : k ∉ st.map (·.1) := by
      intro hk
      obtain ⟨p, hp, hpk⟩ := List.mem_map.mp hk
      exact h (List.any_eq_true.mpr ⟨p, hp, by simp [hpk]⟩)
    simp [h, hk]

theorem set_order (sm sm' : StateMachine) (eid : String) (v : Value) (attrs : Option Json)
    (force : Bool) (ctx : Option Context) (ts : Int) (evs : List SMEvent)
    (h : sm.asyncSet eid v attrs force ctx ts = .ok (sm', evs)) :
    sm'.states.map (·.1) = if lowerAscii eid ∈ sm.states.map (·.1) then sm.states.map (·.1)
                           else sm.states.map (·.1) ++ [lowerAscii eid] := by
  obtain ⟨_, st, _, _, hi⟩ := (asyncSet_bridge sm eid v attrs force ctx ts (sm', evs)).mp h
  obtain ⟨base, hb, s, hs, _⟩ := set_cases sm sm' _ _ _ force ctx ts evs hi
  rw [hs, keys_setItem_order, hb]

theorem remove_order (sm sm' : StateMachine) (eid : String) (ctx : Option Context) (now : Int)
    (b : Bool) (evs : List SMEvent) (h : sm.asyncRemove eid ctx now = .ok (b, sm', evs)) :
    sm'.states.map (·.1) = (sm.states.map (·.1)).filter (· != lowerAscii eid) := by
  have key : ∀ k : String, (delItem sm.states k).map (·.1) = (sm.states.map (·.1)).filter (· != k) := by
    intro k
    unfold delItem
    rw [List.filter_map]
    rfl
  unfold asyncRemove at h
  simp [checkAscii, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · cases h; exact key _
    · cases ctx <;> (cases h; simpa [freshContext] using key (lowerAscii eid))

end HALean.Core.StateMachine
