/-
  Bridges from the helper services to the functions they run (used by the helper specs).

  * `call_bridge`: `Helpers.call` for one explicitly targeted entity is `runService`, the
    effects written, then the timers' ticks.
  * `call_stays_in_domain`: a call changes only entities of the called domain, plus timers that
    finish on the tick (this needs `selectTargets .all` to skip other domains' entities).
  * for every domain, the `handle` of a service is the pure function of the same name followed
    by a state write.
  * the timer invariant (`HALeanSpec.TimerInv`) is kept by every service and by the callback.
-/
import CODE.HALean.Helpers.Component
import SPEC.HALeanSpec.Definitions.Helpers
import SPEC.HALeanSpec.SECONDARY_SPECS.Helpers
import SPEC.HALeanSpec.SPECS_FOR_HUMANS.Correctness.Helpers

namespace HALean.Helpers
open HALean.Core HALean.Template

theorem exec_getEnt {σ} (f : σ → HM σ Unit) (s : σ) :
    (do let e ← getEnt; f e : HM σ Unit).exec s = (f s).exec s := rfl

theorem selectTargets_some (ids : List String) (t : Target) (i : Nat)
    (h : i ∈ selectTargets ids t) : ∃ s, ids[i]? = some s ∧ s ≠ "" := by
  cases t with
  | all =>
    simp [selectTargets] at h
    obtain ⟨hl, hne⟩ := h
    refine ⟨ids[i], by simp [hl], ?_⟩
    intro e; exact hne (by simp [hl, e])
  | ids xs =>
    unfold selectTargets at h
    obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp h
    have hne : a ≠ "" := fun e => by simp [e] at ha
    have hb : (a == "") = false := by simpa using hne
    rw [hb] at ha
    simp only [Bool.false_eq_true, ite_false] at ha
    obtain ⟨hl, he, _⟩ := List.idxOf?_eq_some_iff.mp ha
    exact ⟨a, by simp [hl, he], hne⟩

theorem selectTargets_all_in_domain_aux (ids : List String) (i : Nat) :
    i ∈ selectTargets ids .all → ids[i]? ≠ some "" := by
  intro h; obtain ⟨s, h1, h2⟩ := selectTargets_some ids _ i h; simp [h1, h2]

theorem forIn_inv {α β : Type} (P : β → Prop) (f : α → β → Id (ForInStep β)) (l : List α) (b : β)
    (hb : P b) (hf : ∀ a, a ∈ l → ∀ b, P b → ∃ b', f a b = ForInStep.yield b' ∧ P b') :
    P (Id.run (forIn l b f)) := by
  induction l generalizing b with
  | nil => simpa using hb
  | cons a l ih =>
    obtain ⟨b', h1, h2⟩ := hf a (by simp) b hb
    simp only [List.forIn_cons, h1]
    exact ih b' h2 (fun a ha => hf a (by simp [ha]))

theorem applyEffects_entities (h : Helpers) (es : List Effect) :
    (applyEffects h es).1.entities = h.entities := by
  unfold applyEffects
  rw [show h.entities = ((h, ([] : List Out)) : Helpers × List Out).1.entities from rfl]
  generalize ((h, ([] : List Out)) : Helpers × List Out) = p
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, ih]
    obtain ⟨p1, p2⟩ := p
    cases e <;> rfl

theorem tick_keeps (h : Helpers) (now : Int) (j : Nat) (x : Ent) (hx : x.domain ≠ Timer.DOMAIN)
    (hj : h.entities[j]? = some x) : (h.tick now).1.entities[j]? = some x := by
  unfold Helpers.tick
  simp only [Id.run, pure, bind]
  refine forIn_inv (fun b : Helpers × List Out => b.1.entities[j]? = some x) _ _ _ hj ?_
  intro i _ b hb
  split
  · rename_i t ht
    split
    · refine ⟨_, rfl, ?_⟩
      simp only [applyEffects_entities]
      have : i ≠ j := by rintro rfl; simp_all [Ent.domain]
      simpa [List.getElem?_set_ne this] using hb
    · exact ⟨_, rfl, hb⟩
  · exact ⟨_, rfl, hb⟩

theorem tgt_domain (es : List Ent) (dl : String) (a : Nat) (t : Target)
    (ha : a ∈ selectTargets (es.map fun e => if e.domain == dl then e.entityId else "") t) :
    ∃ y, es[a]? = some y ∧ y.domain = dl := by
  obtain ⟨s, hs, hne⟩ := selectTargets_some _ _ _ ha
  rw [List.getElem?_map] at hs
  cases hy : es[a]? with
  | none => simp [hy] at hs
  | some y =>
    refine ⟨y, rfl, ?_⟩
    by_cases hn : y.domain = dl
    · exact hn
    · simp [hy, hn] at hs
      exact (hne hs).elim

theorem call_stays_in_domain : (HALeanSpec.helpers_call_stays_in_domain) := by
  intro h h' d s data now outs err hc i x hx hd ht
  unfold Helpers.call at hc
  simp only [Id.run, pure, bind] at hc
  repeat' split at hc
  all_goals first
    | (simp at hc; done)
    | (injection hc with h1 _ _; subst h1; exact hx)
    | skip
  injection hc with h1 _ _
  subst h1
  apply tick_keeps _ _ _ _ ht
  refine forIn_inv (fun b : Helpers × List Out × Option PyErr => b.1.entities[i]? = some x) _ _ _ hx ?_
  intro a ha b hb
  obtain ⟨y, hy, hyd⟩ := tgt_domain _ _ _ _ ha
  have : a ≠ i := by rintro rfl; rw [hx] at hy; cases hy; simp_all
  split
  · split
    · refine ⟨_, rfl, ?_⟩
      simp only [applyEffects_entities]
      simpa [List.getElem?_set_ne this] using hb
    · refine ⟨_, rfl, ?_⟩
      simp only [applyEffects_entities]
      simpa [List.getElem?_set_ne this] using hb
  · exact ⟨_, rfl, hb⟩

theorem call_bridge : HALeanSpec.helpers_call_bridge := by
  intro h d s n data now fields validated ids i x h1 h2 h3 h4 h5 h6 h7 h8
  unfold Helpers.call
  simp at h1 h2 h6
  simp [h1, h2, h3, h4, h5, h6, h7, h8, Id.run, bind, pure, forIn]
  exact h2

namespace InputBoolean
theorem h_toggle (e : Entity) (args : List (String × Value)) :
    (handle "toggle" args).exec e = (toggle e, [.write (toggle e).entityId (toggle e).state (toggle e).attrs false], none) := rfl
theorem h_on (e : Entity) (args : List (String × Value)) :
    (handle "turn_on" args).exec e = (turnOn e, [.write (turnOn e).entityId (turnOn e).state (turnOn e).attrs false], none) := rfl
theorem h_off (e : Entity) (args : List (String × Value)) :
    (handle "turn_off" args).exec e = (turnOff e, [.write (turnOff e).entityId (turnOff e).state (turnOff e).attrs false], none) := rfl
end InputBoolean

namespace InputSelect
theorem h_sel (e : Entity) (args : List (String × Value)) (o : String) (h : lkStr args "option" = some o) :
    (handle "select_option" args).exec e = HALeanSpec.selectOutcome (selectOption e o) e := by
  unfold handle
  rw [exec_getEnt]
  simp only [h, show ("select_option" == "set_options") = false from rfl, Bool.false_eq_true, ite_false, Option.getD_some]
  cases hs : selectOption e o <;> rfl
theorem h_first (e : Entity) (args : List (String × Value)) :
    (handle "select_first" args).exec e = HALeanSpec.selectOutcome (selectIndex e 0) e := by
  unfold handle
  rw [exec_getEnt]
  simp only [show ("select_first" == "set_options") = false from rfl, Bool.false_eq_true, ite_false]
  cases hs : selectIndex e 0 <;> rfl
theorem h_last (e : Entity) (args : List (String × Value)) :
    (handle "select_last" args).exec e = HALeanSpec.selectOutcome (selectIndex e (-1)) e := by
  unfold handle
  rw [exec_getEnt]
  simp only [show ("select_last" == "set_options") = false from rfl, Bool.false_eq_true, ite_false]
  cases hs : selectIndex e (-1) <;> rfl
theorem h_next (e : Entity) (args : List (String × Value)) (c : Bool) (h : lk args "cycle" = some (.bool c)) :
    (handle "select_next" args).exec e = HALeanSpec.selectOutcome (offsetIndex e 1 c) e := by
  unfold handle
  rw [exec_getEnt]
  simp only [h, show ("select_next" == "set_options") = false from rfl, Bool.false_eq_true, ite_false]
  cases hs : offsetIndex e 1 c <;> rfl
theorem h_prev (e : Entity) (args : List (String × Value)) (c : Bool) (h : lk args "cycle" = some (.bool c)) :
    (handle "select_previous" args).exec e = HALeanSpec.selectOutcome (offsetIndex e (-1) c) e := by
  unfold handle
  rw [exec_getEnt]
  simp only [h, show ("select_previous" == "set_options") = false from rfl, Bool.false_eq_true, ite_false]
  cases hs : offsetIndex e (-1) c <;> rfl
theorem h_opts (e : Entity) (args : List (String × Value)) :
      (handle "set_options" args).exec e =
        match setOptions e (strList (lk args "options")) with
        | .ok (e', w) => (e', (match w with | some m => [Effect.log "warning" m] | none => []) ++
                              [.write e'.entityId e'.state e'.attrs false], none)
        | .error err => (e, [], some err) := by
  unfold handle
  rw [exec_getEnt]
  simp only [show ("set_options" == "set_options") = true from rfl, ite_true]
  cases hs : setOptions e (strList (lk args "options")) with
  | error err => rfl
  | ok p => obtain ⟨e', w⟩ := p; cases w <;> rfl
end InputSelect

namespace Counter
theorem cfg_inc (e : Entity) : (increment e).cfg = e.cfg := rfl
theorem cfg_dec (e : Entity) : (decrement e).cfg = e.cfg := rfl
theorem cfg_reset (e : Entity) : (reset e).cfg = e.cfg := rfl
theorem h_inc (e : Entity) (args : List (String × Value)) :
    (handle "increment" args).exec e = (increment e, [.write (increment e).entityId (increment e).state (increment e).attrs false], none) := rfl
theorem h_dec (e : Entity) (args : List (String × Value)) :
    (handle "decrement" args).exec e = (decrement e, [.write (decrement e).entityId (decrement e).state (decrement e).attrs false], none) := rfl
theorem h_reset (e : Entity) (args : List (String × Value)) :
    (handle "reset" args).exec e = (reset e, [.write (reset e).entityId (reset e).state (reset e).attrs false], none) := rfl
theorem h_set (e : Entity) (args : List (String × Value)) (v : Int) (h : lk args "value" = some (.int v)) :
      (handle "set_value" args).exec e =
        match setValue e v with
        | .ok e' => (e', [.write e'.entityId e'.state e'.attrs false], none)
        | .error err => (e, [], some err) := by
  unfold handle
  rw [exec_getEnt]
  simp only [h]
  cases hs : setValue e v <;> rfl
end Counter

namespace InputNumber
theorem h_set : ∀ (e : InputNumber.Entity) (args : List (String × Value)) (v : Float), lk args "value" = some (.float v) →
      (InputNumber.handle "set_value" args).exec e =
        match InputNumber.setValue e v with
        | .ok e' => (e', [.write e'.entityId e'.state e'.attrs false], none)
        | .error err => (e, [], some err) := by
  intro e args v hv
  unfold InputNumber.handle
  simp only [hv]
  rw [exec_getEnt]
  cases hs : InputNumber.setValue e v <;> rfl
theorem h_inc : ∀ (e : InputNumber.Entity) (args : List (String × Value)),
      (InputNumber.handle "increment" args).exec e =
        match InputNumber.increment e with
        | .ok e' => (e', [.write e'.entityId e'.state e'.attrs false], none)
        | .error err => (e, [], some err) := by
  intro e args
  unfold InputNumber.handle
  rw [exec_getEnt]
  cases hs : InputNumber.increment e <;> simp only [hs] <;> rfl

theorem h_dec (e : Entity) (args : List (String × Value)) :
      (handle "decrement" args).exec e =
        match decrement e with
        | .ok e' => (e', [.write e'.entityId e'.state e'.attrs false], none)
        | .error err => (e, [], some err) := by
  unfold handle
  rw [exec_getEnt]
  cases hs : decrement e <;> simp only [hs] <;> rfl
end InputNumber

namespace Timer
open HALeanSpec
theorem exec_setEnt {σ} (x : σ) (m : HM σ Unit) (s : σ) : (do setEnt x; m : HM σ Unit).exec s = m.exec x := rfl

theorem fw_exec (ev : String) (ex : Attrs) (e : Entity) :
    ∃ lt, ((fireAndWrite ev ex).exec e).1 = { e with lastTransition := lt } := ⟨_, rfl⟩

theorem atRest_toIdle (e : Entity) : TimerAtRest (toIdle e) := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem cancel_exec (e : Entity) (h : e.state ≠ .idle) :
    ∃ lt, (cancel.exec e).1 = { toIdle e with lastTransition := lt } := by
  unfold cancel
  rw [exec_getEnt]
  have : (e.state == .idle) = false := by simpa using h
  simp only [this]
  exact fw_exec _ _ _
theorem cancel_idle (e : Entity) (h : e.state = .idle) : cancel.exec e = (e, [], none) := by
  unfold cancel
  rw [exec_getEnt]
  have : (e.state == .idle) = true := by simpa using h
  simp only [this]
  rfl

theorem finish_exec (e : Entity) (now : Int) (h : e.state ≠ .idle) :
    ∃ lt, ((finish now).exec e).1 = { toIdle e with lastTransition := lt } := by
  unfold finish
  rw [exec_getEnt]
  have : (e.state == .idle) = false := by simpa using h
  simp only [this]
  exact fw_exec _ _ _
theorem finish_idle (e : Entity) (now : Int) (h : e.state = .idle) : (finish now).exec e = (e, [], none) := by
  unfold finish
  rw [exec_getEnt]
  have : (e.state == .idle) = true := by simpa using h
  simp only [this]
  rfl

theorem finished_exec (e : Entity) (h : TimerInv e) (hd : e.due now = true) :
    ∃ lt, (finished.exec e).1 = { toIdle e with lastTransition := lt } := by
  have hs : e.scheduled = true := by simp [Entity.due] at hd; exact hd.1
  obtain ⟨ha, hsome⟩ := h.2 hs
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
  unfold finished
  rw [exec_getEnt]
  have h1 : (({ e with scheduled := false } : Entity).state != .active) = false := by simp [ha]
  simp only [h1, exec_setEnt, ht]
  simp only [Bool.false_eq_true, ite_false, exec_setEnt]
  exact fw_exec _ _ _

theorem write_emit_fst (ev : Effect) (X : Entity) :
    ((do write; emit ev : HM Entity Unit).exec X).1 = X := rfl

theorem exec_throw {σ} (err : PyErr) (m : HM σ Unit) (s : σ) :
    (do throw err; m : HM σ Unit).exec s = (s, [], some err) := rfl
theorem exec_pure_bind {σ} (m : HM σ Unit) (s : σ) : (do pure (); m : HM σ Unit).exec s = m.exec s := rfl

theorem change_inv (e : Entity) (now d : Int) (h : TimerInv e) : TimerInv ((change now d).exec e).1 := by
  unfold change
  rw [exec_getEnt]
  rcases hE : e.end_ with _ | end_
  · simp only [hE, raise, exec_throw]; exact h
  · simp only [hE]
    repeat' split
    all_goals first
      | (simp only [raise, exec_throw]; exact h)
      | skip
    all_goals simp only [exec_setEnt, write_emit_fst]
    rename_i hn _ _
    have hs : e.scheduled = true := by simpa using hn
    obtain ⟨ha, _⟩ := h.2 hs
    refine ⟨fun hi => ?_, fun _ => ⟨ha, rfl⟩⟩
    exact absurd (ha.symm.trans hi) (by decide)

theorem inv_of_fw (e : Entity) (ev : String) (ex : Attrs) (h : TimerInv e) :
    TimerInv ((fireAndWrite ev ex).exec e).1 := h

theorem start_inv (e : Entity) (now d : Int) : TimerInv ((start now d).exec e).1 := by
  unfold start
  rw [exec_getEnt]
  simp only [exec_setEnt]
  refine ⟨fun hi => ?_, fun _ => ⟨rfl, rfl⟩⟩
  exact absurd (show Status.active = Status.idle from hi) (by decide)

theorem pause_inv (e : Entity) (now : Int) (h : TimerInv e) : TimerInv ((pause now).exec e).1 := by
  unfold pause
  rw [exec_getEnt]
  split
  · simp only [exec_setEnt]
    refine ⟨fun hi => ?_, fun hs => ?_⟩
    · exact absurd (show Status.paused = Status.idle from hi) (by decide)
    · exact absurd (show false = true from hs) (by decide)
  · exact h

theorem cancel_inv (e : Entity) (h : TimerInv e) : TimerInv (cancel.exec e).1 := by
  by_cases hi : e.state = .idle
  · rw [cancel_idle e hi]; exact h
  · obtain ⟨lt, hl⟩ := cancel_exec e hi
    rw [hl]
    exact ⟨fun _ => atRest_toIdle e, fun hs => absurd hs (by simp [toIdle])⟩

theorem finish_inv (e : Entity) (now : Int) (h : TimerInv e) : TimerInv ((finish now).exec e).1 := by
  by_cases hi : e.state = .idle
  · rw [finish_idle e now hi]; exact h
  · obtain ⟨lt, hl⟩ := finish_exec e now hi
    rw [hl]
    exact ⟨fun _ => atRest_toIdle e, fun hs => absurd hs (by simp [toIdle])⟩

theorem finished_inv (e : Entity) (h : TimerInv e) : TimerInv (finished.exec e).1 := by
  unfold finished
  rw [exec_getEnt]
  have h1 : TimerInv ({ e with scheduled := false } : Entity) := by
    refine ⟨fun hi => ?_, fun hs => absurd hs (by simp)⟩
    obtain ⟨a, b, c, d, f⟩ := h.1 hi
    exact ⟨a, rfl, c, d, f⟩
  simp only [exec_setEnt]
  split
  · exact h1
  · split
    · simp only [exec_setEnt]
      exact ⟨fun _ => atRest_toIdle _, fun hs => absurd (show false = true from hs) (by decide)⟩
    · exact h1

theorem handle_inv (e : Entity) (s : String) (args : List (String × Value)) (now : Int) (h : TimerInv e) :
    TimerInv ((handle s args now).exec e).1 := by
  unfold handle
  dsimp only
  split
  · exact start_inv _ _ _
  · exact pause_inv _ _ h
  · exact cancel_inv _ h
  · exact finish_inv _ _ h
  · exact change_inv _ _ _ h

theorem create_inv (cfg : Config) last (e : Entity) (h : Entity.create cfg last = some e) : TimerInv e := by
  unfold Entity.create at h
  split at h
  · split at h
    · cases h
      refine ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun hs => absurd hs (by simp)⟩
    · simp at h
  · cases h
    exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun hs => absurd hs (by simp)⟩

theorem atRest_not_due (e : Entity) (now : Int) (h : TimerAtRest e) : e.due now = false := by
  simp [Entity.due, h.2.1]
end Timer

/-! ## `helper_service_effects` -/

theorem setValue_in_range (e : InputNumber.Entity) (v : Float) (h1 : ¬ (v < e.cfg.min)) (h2 : ¬ (v > e.cfg.max)) :
    InputNumber.setValue e v = .ok { e with value := v } := by
  simp [InputNumber.setValue, InputNumber.inRange, h1, h2]

theorem selectOption_mem (e : InputSelect.Entity) (o : String) (h : o ∈ e.options) :
    InputSelect.selectOption e o = .ok { e with current := o } := by
  simp [InputSelect.selectOption, h]

theorem selectIndex_zero (e : InputSelect.Entity) (x : String) (xs : List String) (h : e.options = x :: xs) :
    InputSelect.selectIndex e 0 = .ok { e with current := x } := by
  unfold InputSelect.selectIndex
  have : InputSelect.atMod e.options 0 = x := by simp [InputSelect.atMod, h]
  rw [this]
  exact selectOption_mem e x (by simp [h])

theorem selectIndex_last (e : InputSelect.Entity) (hne : e.options ≠ []) :
    InputSelect.selectIndex e (-1) = .ok { e with current := e.options.getLast hne } := by
  unfold InputSelect.selectIndex
  have hl : 0 < e.options.length := by
    cases h : e.options with
    | nil => exact absurd h hne
    | cons a l => simp
  have : InputSelect.atMod e.options (-1) = e.options.getLast hne := by
    simp only [InputSelect.atMod]
    have h0 : ((-1 : Int) % (e.options.length : Int)) = (e.options.length : Int) - 1 := by
      have h := Int.add_mul_emod_self_left ((e.options.length : Int) - 1) (e.options.length : Int) (-1)
      rw [show ((e.options.length : Int) - 1) + (e.options.length : Int) * (-1) = -1 by omega] at h
      rw [h]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have h1 : ((-1 : Int) % (e.options.length : Int)).toNat = e.options.length - 1 := by
      rw [h0]; omega
    rw [h1, List.getLast_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  rw [this]
  exact selectOption_mem e _ (List.getLast_mem hne)

namespace Counter
theorem clamp_of (c : Config) (v : Int) (h1 : ∀ M, c.maximum = some M → v ≤ M)
    (h2 : ∀ m, c.minimum = some m → m ≤ v) : clamp c v = v := by
  unfold clamp
  cases hm : c.minimum with
  | none =>
    cases hM : c.maximum with
    | none => simp only [hm, hM]
    | some M => simp only [hm, hM]; exact Int.min_eq_right (h1 M hM)
  | some m =>
    cases hM : c.maximum with
    | none => simp only [hm, hM]; exact Int.max_eq_right (h2 m hm)
    | some M => simp only [hm, hM]; rw [Int.max_eq_right (h2 m hm)]; exact Int.min_eq_right (h1 M hM)

theorem setValue_off_step (e : Entity) (v : Int) (h : v % e.cfg.step ≠ 0) :
    ∃ err, setValue e v = .error err := by
  have hs : ∃ err, setValue.stepCheck e v = .error err := by
    unfold setValue.stepCheck
    by_cases h0 : (e.cfg.step == 0) = true
    · simp [h0]
    · have h0' : e.cfg.step ≠ 0 := by simpa using h0
      simp [h0', h]
  unfold setValue setValue.rest
  repeat' split
  all_goals first | exact ⟨_, rfl⟩ | exact hs
end Counter

end HALean.Helpers
