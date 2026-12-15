/-
  Bridges from the helper services to the functions they run (used by the helper specs).

  * `call_bridge`: `Helpers.call` for one explicitly targeted entity is `runService`, the
    effects written, then the timers' ticks.
  * `call_stays_in_domain`: a call leaves every entity of another domain unchanged, except a
    timer that is due, which finishes on the closing tick exactly as `Timer.finished` leaves it
    (this needs `selectTargets .all` to skip other domains' entities).
    On a validated call it does finish (`tick_finishes`). Both come from `call_frame`: an entity
    the call does not select is unchanged when the closing tick starts.
  * `call_all_bridge`: the same frame for a validated `entity_id: all` call, at `Helpers.call`.
  * `InputSelect.decode_accepts_iff`, `InputSelect.create_initial`: config validation accepts
    exactly when `initial` is among the options; with `initial` set the helper starts on it.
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
    unfold selectTargets at h
    obtain ⟨⟨s, j⟩, hm, hj⟩ := List.mem_filterMap.mp h
    have hne : s ≠ "" := fun e => by simp [e] at hj
    have hb : (s == "") = false := by simpa using hne
    simp only [hb, Bool.false_eq_true, ite_false, Option.some.injEq] at hj
    subst hj
    have := List.mem_zipIdx hm
    simp at this
    obtain ⟨hl, he⟩ := this
    exact ⟨s, by simp [hl, he], hne⟩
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

/-! ## The service handlers, each run on one entity (for `helper_service_effects`) -/

/-- What each plain helper service runs and writes. Proved here from the handlers themselves. -/
theorem service_handlers_exec :
    -- the input_boolean services run `turnOn`/`turnOff`/`toggle` and write the state
      (∀ (e : InputBoolean.Entity) (args : List (String × Value)),
        (InputBoolean.handle "turn_on" args).exec e =
          (InputBoolean.turnOn e, [.write (InputBoolean.turnOn e).entityId (InputBoolean.turnOn e).state (InputBoolean.turnOn e).attrs false], none))
    ∧ (∀ (e : InputBoolean.Entity) (args : List (String × Value)),
        (InputBoolean.handle "turn_off" args).exec e =
          (InputBoolean.turnOff e, [.write (InputBoolean.turnOff e).entityId (InputBoolean.turnOff e).state (InputBoolean.turnOff e).attrs false], none))
    ∧ (∀ (e : InputBoolean.Entity) (args : List (String × Value)),
        (InputBoolean.handle "toggle" args).exec e =
          (InputBoolean.toggle e, [.write (InputBoolean.toggle e).entityId (InputBoolean.toggle e).state (InputBoolean.toggle e).attrs false], none))
    -- input_number `set_value`, input_select `select_option`/`select_first`/`select_last`
    ∧ (∀ (e : InputNumber.Entity) (args : List (String × Value)) (v : Float), lk args "value" = some (.float v) →
        (InputNumber.handle "set_value" args).exec e =
          match InputNumber.setValue e v with
          | .ok e' => (e', [.write e'.entityId e'.state e'.attrs false], none)
          | .error err => (e, [], some err))
    ∧ (∀ (e : InputSelect.Entity) (args : List (String × Value)) (o : String), lkStr args "option" = some o →
        (InputSelect.handle "select_option" args).exec e = HALeanSpec.selectOutcome (InputSelect.selectOption e o) e)
    ∧ (∀ (e : InputSelect.Entity) (args : List (String × Value)),
        (InputSelect.handle "select_first" args).exec e = HALeanSpec.selectOutcome (InputSelect.selectIndex e 0) e)
    ∧ (∀ (e : InputSelect.Entity) (args : List (String × Value)),
        (InputSelect.handle "select_last" args).exec e = HALeanSpec.selectOutcome (InputSelect.selectIndex e (-1)) e)
    -- counter `increment`/`decrement`/`reset`/`set_value`
    ∧ (∀ (e : Counter.Entity) (args : List (String × Value)),
        (Counter.handle "increment" args).exec e =
          (Counter.increment e, [.write (Counter.increment e).entityId (Counter.increment e).state (Counter.increment e).attrs false], none))
    ∧ (∀ (e : Counter.Entity) (args : List (String × Value)),
        (Counter.handle "decrement" args).exec e =
          (Counter.decrement e, [.write (Counter.decrement e).entityId (Counter.decrement e).state (Counter.decrement e).attrs false], none))
    ∧ (∀ (e : Counter.Entity) (args : List (String × Value)),
        (Counter.handle "reset" args).exec e =
          (Counter.reset e, [.write (Counter.reset e).entityId (Counter.reset e).state (Counter.reset e).attrs false], none))
    ∧ (∀ (e : Counter.Entity) (args : List (String × Value)) (v : Int), lk args "value" = some (.int v) →
        (Counter.handle "set_value" args).exec e =
          match Counter.setValue e v with
          | .ok e' => (e', [.write e'.entityId e'.state e'.attrs false], none)
          | .error err => (e, [], some err)) := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, ?_⟩
  · intro e args v hv
    unfold InputNumber.handle
    simp only [hv]
    rw [exec_getEnt]
    cases hs : InputNumber.setValue e v <;> rfl
  · intro e args o h
    unfold InputSelect.handle
    rw [exec_getEnt]
    simp only [h, show ("select_option" == "set_options") = false from rfl, Bool.false_eq_true, ite_false, Option.getD_some]
    cases hs : InputSelect.selectOption e o <;> rfl
  · intro e args
    unfold InputSelect.handle
    rw [exec_getEnt]
    simp only [show ("select_first" == "set_options") = false from rfl, Bool.false_eq_true, ite_false]
    cases hs : InputSelect.selectIndex e 0 <;> rfl
  · intro e args
    unfold InputSelect.handle
    rw [exec_getEnt]
    simp only [show ("select_last" == "set_options") = false from rfl, Bool.false_eq_true, ite_false]
    cases hs : InputSelect.selectIndex e (-1) <;> rfl
  · intro e args v h
    unfold Counter.handle
    rw [exec_getEnt]
    simp only [h]
    cases hs : Counter.setValue e v <;> rfl

/-! ## `input_select_create_valid`: the configuration decoder -/

namespace InputSelect
/-- Config validation refuses an `initial` that is not among the options. -/
theorem decode_initial (id : String) (v : Value) (cfg : Config) (w : Option String)
    (h : decode id v = .ok (cfg, w)) : ∀ i, cfg.initial = some i → i ∈ cfg.options := by
  unfold decode at h
  simp only [bind, Except.bind] at h
  cases hr : runDict fields v with
  | error e => simp [hr] at h
  | ok kvs =>
    simp only [hr] at h
    cases hi : lkStr kvs "initial" with
    | none =>
      simp only [hi, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      intro i hi'; cases hi'
    | some i0 =>
      simp only [hi] at h
      by_cases hc : (strList (lk kvs "options")).contains i0 = true
      · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        intro i hi'
        cases hi'
        simp only [dedup]
        exact List.mem_eraseDups.mpr (List.contains_iff_mem.mp hc)
      · have hm : i0 ∉ strList (lk kvs "options") := fun hm => hc (List.contains_iff_mem.mpr hm)
        simp [hm, invalid, throw, throwThe, MonadExceptOf.throw] at h
end InputSelect

/-! ## `helpers_call_stays_in_domain` -/

theorem Timer.finished_not_scheduled (t : Timer.Entity) : (Timer.finished.exec t).1.scheduled = false := by
  unfold Timer.finished
  rw [exec_getEnt]
  simp only [Timer.exec_setEnt]
  split
  · rfl
  · split
    · obtain ⟨lt, h⟩ := Timer.fw_exec "timer.finished" _ (Timer.toIdle { t with scheduled := false })
      simp only [Timer.exec_setEnt]
      rw [h]; rfl
    · rfl

theorem Timer.finished_not_due (t : Timer.Entity) (now : Int) : (Timer.finished.exec t).1.due now = false := by
  simp [Timer.Entity.due, Timer.finished_not_scheduled]

/-- What a clock tick does to one entity: nothing, unless it is a timer that is due, which finishes. -/
theorem tick_frame (h : Helpers) (now : Int) (j : Nat) (x : Ent) (hj : h.entities[j]? = some x) :
    (h.tick now).1.entities[j]? = some x ∨
      ∃ t, x = .timer t ∧ t.due now = true ∧
        (h.tick now).1.entities[j]? = some (.timer (Timer.finished.exec t).1) := by
  unfold Helpers.tick
  simp only [Id.run, pure, bind]
  refine forIn_inv (fun b : Helpers × List Out => b.1.entities[j]? = some x ∨
      ∃ t, x = .timer t ∧ t.due now = true ∧
        b.1.entities[j]? = some (.timer (Timer.finished.exec t).1)) _ _ _ (Or.inl hj) ?_
  intro i _ b hb
  split
  · rename_i t ht
    split
    · rename_i hdue
      refine ⟨_, rfl, ?_⟩
      simp only [applyEffects_entities]
      by_cases hij : i = j
      · subst hij
        rcases hb with hb | ⟨t0, rfl, hd0, hb⟩
        · rw [ht] at hb; cases hb
          refine Or.inr ⟨t, rfl, hdue, ?_⟩
          have hlt : i < b.1.entities.length := by
            rcases Nat.lt_or_ge i b.1.entities.length with h | h
            · exact h
            · rw [List.getElem?_eq_none h] at ht; cases ht
          simp [List.getElem?_set_self hlt]
        · rw [ht] at hb; cases hb
          rw [Timer.finished_not_due] at hdue; cases hdue
      · rcases hb with hb | ⟨t0, rfl, hd0, hb⟩
        · left; simpa [List.getElem?_set_ne hij] using hb
        · right; exact ⟨t0, rfl, hd0, by simpa [List.getElem?_set_ne hij] using hb⟩
    · exact ⟨_, rfl, hb⟩
  · exact ⟨_, rfl, hb⟩

theorem forIn_reach {α β : Type} (P Q : β → Prop) (f : α → β → Id (ForInStep β)) (j : α) (l : List α) (b : β)
    (hQ : ∀ a, a ∈ l → ∀ b, Q b → ∃ b', f a b = ForInStep.yield b' ∧ Q b')
    (hP : ∀ a, a ∈ l → a ≠ j → ∀ b, P b → ∃ b', f a b = ForInStep.yield b' ∧ P b')
    (hj : ∀ b, P b → ∃ b', f j b = ForInStep.yield b' ∧ Q b')
    (hb : P b) (hmem : j ∈ l) : Q (Id.run (forIn l b f)) := by
  induction l generalizing b with
  | nil => cases hmem
  | cons a l ih =>
    by_cases haj : a = j
    · subst haj
      obtain ⟨b', h1, h2⟩ := hj b hb
      simp only [List.forIn_cons, h1]
      exact forIn_inv Q f l b' h2 (fun a ha => hQ a (by simp [ha]))
    · obtain ⟨b', h1, h2⟩ := hP a (by simp) haj b hb
      simp only [List.forIn_cons, h1]
      have hm : j ∈ l := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h.symm haj
        · exact h
      exact ih b' (fun a ha => hQ a (by simp [ha])) (fun a ha => hP a (by simp [ha])) h2 hm

theorem tick_finishes (h : Helpers) (now : Int) (j : Nat) (t : Timer.Entity)
    (hj : h.entities[j]? = some (.timer t)) (hd : t.due now = true) :
    (h.tick now).1.entities[j]? = some (.timer (Timer.finished.exec t).1) := by
  have hlt : j < h.entities.length := by
    rcases Nat.lt_or_ge j h.entities.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hj; cases hj
  unfold Helpers.tick
  simp only [Id.run, pure, bind]
  refine forIn_reach (fun b : Helpers × List Out => b.1.entities[j]? = some (.timer t))
    (fun b : Helpers × List Out => b.1.entities[j]? = some (.timer (Timer.finished.exec t).1))
    _ j _ _ ?_ ?_ ?_ hj (List.mem_range.mpr hlt)
  · intro i _ b hb
    split
    · rename_i t' ht
      split
      · rename_i hdue
        refine ⟨_, rfl, ?_⟩
        simp only [applyEffects_entities]
        by_cases hij : i = j
        · subst hij
          rw [ht] at hb; cases hb
          rw [Timer.finished_not_due] at hdue; cases hdue
        · simpa [List.getElem?_set_ne hij] using hb
      · exact ⟨_, rfl, hb⟩
    · exact ⟨_, rfl, hb⟩
  · intro i _ hij b hb
    split
    · split
      · refine ⟨_, rfl, ?_⟩
        simp only [applyEffects_entities]
        simpa [List.getElem?_set_ne hij] using hb
      · exact ⟨_, rfl, hb⟩
    · exact ⟨_, rfl, hb⟩
  · intro b hb
    split
    · rename_i t' ht
      rw [ht] at hb; cases hb
      simp only [hd, ite_true]
      refine ⟨_, rfl, ?_⟩
      simp only [applyEffects_entities]
      have hlt' : j < b.1.entities.length := by
        rcases Nat.lt_or_ge j b.1.entities.length with h' | h'
        · exact h'
        · rw [List.getElem?_eq_none h'] at ht; cases ht
      simp [List.getElem?_set_self hlt']
    · rename_i hne
      exact absurd hb (hne t)

theorem call_frame (h h' : Helpers) (d s : String) (data : List (String × Value)) (now : Int)
    (outs : List Out) (err : Option PyErr) (hc : h.call d s data now = .ok h' outs err)
    (i : Nat) (x : Ent) (hx : h.entities[i]? = some x)
    (hnt : ∀ n fields validated tg, (servicesOf d.toLower).find? (·.1 == s.toLower) = some (n, fields) →
      validateEntityCall fields data = .ok validated → targetOf validated = .ok tg →
      i ∉ selectTargets (h.entities.map fun e => if e.domain == d.toLower then e.entityId else "") tg) :
    (h' = h ∧ (h.loaded.contains d.toLower = false ∨
        (servicesOf d.toLower).find? (·.1 == s.toLower) = none ∨
        ∃ n fields e, (servicesOf d.toLower).find? (·.1 == s.toLower) = some (n, fields) ∧
          validateEntityCall fields data = .error e)) ∨
      ∃ hm : Helpers, hm.entities[i]? = some x ∧ h' = (hm.tick now).1 := by
  unfold Helpers.call at hc
  simp only [Id.run, pure, bind] at hc
  repeat' split at hc
  all_goals first
    | (simp at hc; done)
    | (injection hc with h1 _ _; subst h1
       refine Or.inl ⟨rfl, Or.inl ?_⟩
       simp_all
       done)
    | (injection hc with h1 _ _; subst h1
       refine Or.inl ⟨rfl, Or.inr (Or.inl ?_)⟩
       apply Option.eq_none_iff_forall_ne_some.mpr
       rintro ⟨a, b⟩ hp
       simp_all
       done)
    | (injection hc with h1 _ _; subst h1
       exact Or.inl ⟨rfl, Or.inr (Or.inr ⟨_, _, _, ‹List.find? _ _ = some _›, ‹validateEntityCall _ _ = .error _›⟩)⟩)
    | skip
  injection hc with h1 _ _
  subst h1
  have hni := hnt _ _ _ _ ‹List.find? _ _ = some _› ‹validateEntityCall _ _ = .ok _› ‹targetOf _ = .ok _›
  refine Or.inr ⟨_, ?_, rfl⟩
  refine forIn_inv (fun b : Helpers × List Out × Option PyErr => b.1.entities[i]? = some x) _ _ _ hx ?_
  intro a ha b hb
  have : a ≠ i := by rintro rfl; exact hni ha
  split
  · split
    · refine ⟨_, rfl, ?_⟩
      simp only [applyEffects_entities]
      simpa [List.getElem?_set_ne this] using hb
    · refine ⟨_, rfl, ?_⟩
      simp only [applyEffects_entities]
      simpa [List.getElem?_set_ne this] using hb
  · exact ⟨_, rfl, hb⟩

theorem call_stays_in_domain : (HALeanSpec.helpers_call_stays_in_domain) := by
  have hnt : ∀ (h : Helpers) (d : String) (i : Nat) (x : Ent), h.entities[i]? = some x → x.domain ≠ d.toLower →
      ∀ tg, i ∉ selectTargets (h.entities.map fun e => if e.domain == d.toLower then e.entityId else "") tg := by
    intro h d i x hx hd tg ha
    obtain ⟨y, hy, hyd⟩ := tgt_domain _ _ _ _ ha
    rw [hx] at hy; cases hy; exact hd hyd
  constructor
  · intro h h' d s data now outs err hc i x hx hd
    rcases call_frame h h' d s data now outs err hc i x hx (fun _ _ _ tg _ _ _ => hnt h d i x hx hd tg) with
      ⟨rfl, -⟩ | ⟨hm, hmi, rfl⟩
    · exact Or.inl hx
    · exact tick_frame hm now i x hmi
  · intro h h' d s n data now fields validated outs err i t hl hf hv hc hx hd hdue
    rcases call_frame h h' d s data now outs err hc i _ hx
        (fun _ _ _ tg _ _ _ => hnt h d i _ hx hd tg) with
      ⟨-, hl' | hf' | ⟨n', fields', e, hf', hv'⟩⟩ | ⟨hm, hmi, rfl⟩
    · rw [hl] at hl'; cases hl'
    · rw [hf] at hf'; cases hf'
    · rw [hf] at hf'; cases hf'; rw [hv] at hv'; cases hv'
    · exact tick_finishes hm now i t hmi hdue

/-- A validated `entity_id: all` call leaves every entity it does not select unchanged, except a
timer that is due, which finishes on the closing tick. -/
theorem call_all_bridge (h h' : Helpers) (d s n : String) (data : List (String × Value)) (now : Int)
    (fields : List Field) (validated : List (String × Value)) (outs : List Out) (err : Option PyErr)
    (hf : (servicesOf d.toLower).find? (·.1 == s.toLower) = some (n, fields))
    (hv : validateEntityCall fields data = .ok validated)
    (ht : targetOf validated = .ok .all)
    (hc : h.call d s data now = .ok h' outs err)
    (i : Nat) (x : Ent) (hx : h.entities[i]? = some x)
    (hi : i ∉ selectTargets (h.entities.map fun e => if e.domain == d.toLower then e.entityId else "") .all) :
    h'.entities[i]? = some x ∨
      ∃ t, x = .timer t ∧ t.due now = true ∧ h'.entities[i]? = some (.timer (Timer.finished.exec t).1) := by
  rcases call_frame h h' d s data now outs err hc i x hx (by
      intro n' fields' validated' tg hf' hv' ht'
      rw [hf] at hf'; cases hf'; rw [hv] at hv'; cases hv'; rw [ht] at ht'; cases ht'
      exact hi) with ⟨rfl, -⟩ | ⟨hm, hmi, rfl⟩
  · exact Or.inl hx
  · exact tick_frame hm now i x hmi

namespace InputSelect
/-- With `initial` set, the helper starts on it, whatever state is restored. -/
theorem create_initial (cfg : Config) (last : Option String) (i : String) (h : cfg.initial = some i) :
    (Entity.create cfg last).current = i := by
  simp [Entity.create, h]

/-- Config validation, once the schema has accepted the settings, accepts exactly when `initial`
(if given) is among the options. -/
theorem decode_accepts_iff (id : String) (v : Value) (kvs : List (String × Value))
    (hr : runDict fields v = .ok kvs) :
    (∃ r, decode id v = .ok r) ↔ ∀ i, lkStr kvs "initial" = some i → i ∈ strList (lk kvs "options") := by
  unfold decode
  simp only [bind, Except.bind, hr]
  cases hi : lkStr kvs "initial" with
  | none => simp [pure, Except.pure]
  | some i0 =>
    by_cases hc : (strList (lk kvs "options")).contains i0 = true
    · have hm : i0 ∈ strList (lk kvs "options") := List.contains_iff_mem.mp hc
      simp [hm, pure, Except.pure]
    · have hm : i0 ∉ strList (lk kvs "options") := fun hm => hc (List.contains_iff_mem.mpr hm)
      simp [hm, invalid, throw, throwThe, MonadExceptOf.throw]
end InputSelect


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
