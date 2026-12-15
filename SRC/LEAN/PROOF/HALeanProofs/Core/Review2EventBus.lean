/-
  Second spec review: event-bus statements on the entry points: a listener registered by a
  top-level `listen_once` receives at most one event of any kind, and unsubscribing keeps
  every other listener.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.Core.EventBusProofs

namespace HALean.Core.EventBus

/-- Job `k` is a one-time job wherever it is stored, and every delivery to `k` was a one-time
delivery. -/
def OO (k : Nat) (b : Bus) : Prop :=
  k < b.nextKey ∧ (∀ x, InTable x b.listeners → x.key = k → x.once = true) ∧
    (∀ d ∈ b.deliveries, d.job = k → d.once = true)

theorem OO.of_rstep {k : Nat} {b b' : Bus} (h : RStep b b') (hi : OO k b) : OO k b' := by
  refine ⟨Nat.lt_of_lt_of_le hi.1 h.2.2.2, fun x hx e => ?_, by rw [h.1]; exact hi.2.2⟩
  rcases h.2.2.1 x hx with hb | hk
  · exact hi.2.1 x hb e
  · exact absurd hi.1 (by rw [← e]; exact Nat.not_lt.mpr hk)

theorem callListener_OO {k now : Nat} {b : Bus} {job : Job} {ev : Event}
    (hj : job.key = k → job.once = true) (hi : OO k b) : OO k (callListener now b job ev).1 := by
  unfold callListener
  dsimp only
  have base : OO k { b with
      deliveries := { job := job.key, once := job.once, listener := job.listener, event := ev } :: b.deliveries,
      received := (job.key, b.receivedOf job.key + 1) :: b.received } := by
    refine ⟨hi.1, hi.2.1, ?_⟩
    intro d hd e
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hj e
    · exact hi.2.2 d hd e
  split
  · exact OO.of_rstep (runReactions_rstep ..) base
  · exact base

theorem runJob_OO {k now : Nat} {b : Bus} {job : Job} {ev : Event}
    (hj : job.key = k → job.once = true) (hi : OO k b) : OO k (runJob now b job ev).1 := by
  unfold runJob
  split
  · exact hi
  split
  · split
    · exact hi
    · have h1 := OO.of_rstep (asyncRemoveListener_rstep b job.eventType job.key) hi
      exact callListener_OO hj h1
  · exact callListener_OO hj hi

theorem dispatchLoop_OO {k now : Nat} {q : Queued} (acc : Bus × Option Event) (js : List Job)
    (hjs : ∀ j ∈ js, j.key = k → j.once = true) (hi : OO k acc.1) :
    OO k (dispatchLoop now q acc js).1 := by
  induction js generalizing acc with
  | nil => exact hi
  | cons j js ih =>
    have hrest : ∀ j ∈ js, j.key = k → j.once = true := fun j' h => hjs j' (List.mem_cons_of_mem _ h)
    have hj := hjs j (List.mem_cons_self ..)
    obtain ⟨b, ev?⟩ := acc
    simp only [dispatchLoop]
    split
    · exact ih _ hrest hi
    · exact ih _ hrest hi
    · have h0 := OO.of_rstep (ensureEvent_rstep b q ev?) hi
      generalize ensureEvent b q ev? = m at h0 ⊢
      obtain ⟨b0, ev⟩ := m
      dsimp only
      have h1 := runJob_OO (now := now) (ev := ev) hj h0
      generalize runJob now b0 j ev = r at h1 ⊢
      obtain ⟨b1, err⟩ := r
      exact ih _ hrest (OO.of_rstep (logJobError_rstep b1 err) h1)

theorem dispatch_OO {k now : Nat} {b : Bus} {q : Queued} (hi : OO k b) : OO k (dispatch now b q) :=
  dispatchLoop_OO (b, none) _ (fun _ h => hi.2.1 _ (inTable_snapshot h)) hi

theorem drain_OO {k now : Nat} (n : Nat) {b : Bus} (hi : OO k b) : OO k (drain now n b) := by
  induction n generalizing b with
  | zero => exact hi
  | succ n ih =>
    simp only [drain]
    split
    · exact hi
    · exact ih (dispatch_OO (b := { b with queue := _ }) hi)

theorem asyncFire_OO {k now : Nat} {b b' : Bus} {f : FireArgs} {ctx : Option Context}
    (h : asyncFire now b f ctx = .ok b') (hi : OO k b) : OO k b' := by
  unfold asyncFire at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · generalize hq : fireNested b (mkQueued now f ctx) = r at h
      obtain ⟨b1, e⟩ := r
      cases e with
      | none =>
        injection h with h; subst h
        have := fireNested_rstep b (mkQueued now f ctx)
        rw [hq] at this
        exact OO.of_rstep this hi
      | some e => cases h
    · injection h with h; subst h
      exact drain_OO _ (dispatch_OO (b := { b with dispatching := true, queuedCount := 0 }) hi)

theorem step_OO {k now : Nat} {b : Bus} (op : Op) (hi : OO k b) : OO k (step now b op).1 := by
  cases op with
  | init counts =>
    have hf := initTable_fresh b.nextKey counts
    refine ⟨Nat.lt_of_lt_of_le hi.1 hf.2, fun x hx e => ?_, hi.2.2⟩
    have := hf.1 x hx
    rw [e] at this; exact absurd hi.1 (Nat.not_lt.mpr this)
  | listeners => exact hi
  | fire f =>
    simp only [step]
    split
    · rename_i b' h; exact asyncFire_OO h hi
    · exact hi
  | call r =>
    simp only [step]
    split
    · rename_i b' h
      cases r with
      | listen => exact OO.of_rstep (listenOp_rstep h) hi
      | unsub => exact OO.of_rstep (unsubOp_rstep h) hi
      | raise => cases h
      | fire => cases h; exact hi
    · exact hi

theorem run_OO {k : Nat} (ops : List (Nat × Op)) {b : Bus} (hi : OO k b) : OO k (run b ops) := by
  induction ops generalizing b with
  | nil => exact hi
  | cons op ops ih => exact ih (step_OO _ hi)

/-- Every delivery was to a job whose key was already handed out. -/
def DJ (b : Bus) : Prop := ∀ d ∈ b.deliveries, d.job < b.nextKey

theorem DJ.of_rstep {b b' : Bus} (h : RStep b b') (hi : DJ b) : DJ b' := by
  intro d hd
  rw [h.1] at hd
  exact Nat.lt_of_lt_of_le (hi d hd) h.2.2.2

theorem callListener_DJ {now : Nat} {b : Bus} {job : Job} {ev : Event}
    (hj : job.key < b.nextKey) (hi : DJ b) : DJ (callListener now b job ev).1 := by
  unfold callListener
  dsimp only
  have base : DJ { b with
      deliveries := { job := job.key, once := job.once, listener := job.listener, event := ev } :: b.deliveries,
      received := (job.key, b.receivedOf job.key + 1) :: b.received } := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hj
    · exact hi d hd
  split
  · exact DJ.of_rstep (runReactions_rstep ..) base
  · exact base

theorem callListener_nextKey (now : Nat) (b : Bus) (job : Job) (ev : Event) :
    b.nextKey ≤ (callListener now b job ev).1.nextKey := by
  unfold callListener
  dsimp only
  split
  · exact (runReactions_rstep now ev { b with deliveries := { job := job.key, once := job.once, listener := job.listener, event := ev } :: b.deliveries, received := (job.key, b.receivedOf job.key + 1) :: b.received } job.react).2.2.2
  · exact Nat.le_refl _

theorem runJob_nextKey (now : Nat) (b : Bus) (job : Job) (ev : Event) :
    b.nextKey ≤ (runJob now b job ev).1.nextKey := by
  unfold runJob
  split
  · exact Nat.le_refl _
  split
  · split
    · exact Nat.le_refl _
    · exact Nat.le_trans (asyncRemoveListener_rstep b job.eventType job.key).2.2.2
        (callListener_nextKey now { asyncRemoveListener b job.eventType job.key with onceRemoved := job.key :: (asyncRemoveListener b job.eventType job.key).onceRemoved } job ev)
  · exact callListener_nextKey ..

theorem runJob_DJ {now : Nat} {b : Bus} {job : Job} {ev : Event}
    (hj : job.key < b.nextKey) (hi : DJ b) : DJ (runJob now b job ev).1 := by
  unfold runJob
  split
  · exact hi
  split
  · split
    · exact hi
    · have h1 := DJ.of_rstep (asyncRemoveListener_rstep b job.eventType job.key) hi
      exact callListener_DJ (Nat.lt_of_lt_of_le hj (asyncRemoveListener_rstep b job.eventType job.key).2.2.2) h1
  · exact callListener_DJ hj hi

theorem dispatchLoop_DJ {now : Nat} {q : Queued} (acc : Bus × Option Event) (js : List Job)
    (hjs : ∀ j ∈ js, j.key < acc.1.nextKey) (hi : DJ acc.1) :
    DJ (dispatchLoop now q acc js).1 ∧ acc.1.nextKey ≤ (dispatchLoop now q acc js).1.nextKey := by
  induction js generalizing acc with
  | nil => exact ⟨hi, Nat.le_refl _⟩
  | cons j js ih =>
    have hj := hjs j (List.mem_cons_self ..)
    obtain ⟨b, ev?⟩ := acc
    simp only [dispatchLoop]
    split
    · exact ih _ (fun j' h => hjs j' (List.mem_cons_of_mem _ h)) hi
    · exact ih _ (fun j' h => hjs j' (List.mem_cons_of_mem _ h)) hi
    · have h0 := ensureEvent_rstep b q ev?
      have h0d := DJ.of_rstep h0 hi
      generalize ensureEvent b q ev? = m at h0 h0d ⊢
      obtain ⟨b0, ev⟩ := m
      dsimp only
      have hk0 := h0.2.2.2
      have h1 := runJob_DJ (now := now) (ev := ev) (Nat.lt_of_lt_of_le hj hk0) h0d
      have hk1 := runJob_nextKey now b0 j ev
      generalize runJob now b0 j ev = r at h1 hk1 ⊢
      obtain ⟨b1, err⟩ := r
      have h2 := DJ.of_rstep (logJobError_rstep b1 err) h1
      have hk2 := (logJobError_rstep b1 err).2.2.2
      have := ih (logJobError b1 err, some ev)
        (fun j' h => Nat.lt_of_lt_of_le (hjs j' (List.mem_cons_of_mem _ h))
          (Nat.le_trans hk0 (Nat.le_trans hk1 hk2))) h2
      exact ⟨this.1, Nat.le_trans hk0 (Nat.le_trans hk1 (Nat.le_trans hk2 this.2))⟩


theorem dispatch_DJ {now : Nat} {b : Bus} {q : Queued} (hw : WF b) (hi : DJ b) :
    DJ (dispatch now b q) :=
  (dispatchLoop_DJ (now := now) (q := q) (b, none) _
    (fun _ h => hw.lt _ (inTable_snapshot h)) hi).1

theorem drain_DJ {now : Nat} (n : Nat) {b : Bus} (hw : WF b) (hi : DJ b) : DJ (drain now n b) := by
  induction n generalizing b with
  | zero => exact hi
  | succ n ih =>
    simp only [drain]
    split
    · exact hi
    · exact ih (dispatch_wf now _ _ (WF.same hw rfl rfl rfl)) (dispatch_DJ (WF.same hw rfl rfl rfl) hi)

theorem asyncFire_DJ {now : Nat} {b b' : Bus} {f : FireArgs} {ctx : Option Context}
    (h : asyncFire now b f ctx = .ok b') (hw : WF b) (hi : DJ b) : DJ b' := by
  unfold asyncFire at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · generalize hq : fireNested b (mkQueued now f ctx) = r at h
      obtain ⟨b1, e⟩ := r
      cases e with
      | none =>
        injection h with h; subst h
        have := fireNested_rstep b (mkQueued now f ctx)
        rw [hq] at this
        exact DJ.of_rstep this hi
      | some e => cases h
    · injection h with h; subst h
      have hw1 : WF { b with dispatching := true, queuedCount := 0 } := WF.same hw rfl rfl rfl
      exact drain_DJ _ (dispatch_wf now _ _ hw1) (dispatch_DJ hw1 hi)

theorem step_DJ {now : Nat} {b : Bus} (op : Op) (hw : WF b) (hi : DJ b) : DJ (step now b op).1 := by
  cases op with
  | init counts =>
    have hf := initTable_fresh b.nextKey counts
    intro d hd
    exact Nat.lt_of_lt_of_le (hi d hd) hf.2
  | listeners => exact hi
  | fire f =>
    simp only [step]
    split
    · rename_i b' h; exact asyncFire_DJ h hw hi
    · exact hi
  | call r =>
    simp only [step]
    split
    · rename_i b' h
      cases r with
      | listen => exact DJ.of_rstep (listenOp_rstep h) hi
      | unsub => exact DJ.of_rstep (unsubOp_rstep h) hi
      | raise => cases h
      | fire => cases h; exact hi
    · exact hi

theorem run_DJ (ops : List (Nat × Op)) {b : Bus} (hw : WF b) (hi : DJ b) : DJ (run b ops) := by
  induction ops generalizing b with
  | nil => exact hi
  | cons op ops ih => exact ih (step_wf _ _ _ hw) (step_DJ _ hw hi)

/-- A new one-time listener starts out `OO`. -/
theorem listenOnce_OO {b b' : Bus} {id et : String} {react : List Reaction} {rt : Option Nat}
    (hw : WF b) (hd : DJ b) (h : listenOp b id et true none none react rt = .ok b') :
    OO b.nextKey b' := by
  unfold listenOp at h
  simp only [asyncListenOnce] at h
  injection h with h
  subst h
  refine ⟨?_, fun x hx e => ?_, ?_⟩
  · simp [listenFilterableJob]
  · simp only [listenFilterableJob] at hx
    rcases inTable_set hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · have := hw.lt x (inTable_touch (inTable_get hx))
        rw [e] at this; exact absurd this (Nat.lt_irrefl _)
      · simp at hx; subst hx; rfl
    · have := hw.lt x (inTable_touch hx)
      rw [e] at this; exact absurd this (Nat.lt_irrefl _)
  · intro d hdm e
    have := hd d hdm
    rw [e] at this; exact absurd this (Nat.lt_irrefl _)

theorem DJ_new : DJ Bus.new := by
  intro d hd; simp [Bus.new] at hd

theorem once_at_most_once_listen (ops : List (Nat × Op)) (now : Nat) (id et : String)
    (react : List Reaction) (rt : Option Nat) (later : List (Nat × Op)) :
    jobCount (run Bus.new ops).nextKey
      (run Bus.new (ops ++ (now, .call (.listen id et true none none react rt)) :: later)).deliveries ≤ 1 := by
  have hw := reachable_wf ops
  have hd : DJ (run Bus.new ops) := run_DJ ops wf_new DJ_new
  have hex : ∃ b1, listenOp (run Bus.new ops) id et true none none react rt = .ok b1 :=
    by
      cases hl : listenOp (run Bus.new ops) id et true none none react rt with
      | ok b1 => exact ⟨b1, rfl⟩
      | error e =>
        exfalso
        unfold listenOp at hl
        simp only [asyncListenOnce] at hl
        cases hl
  obtain ⟨b1, hl⟩ := hex
  have hoo : OO (run Bus.new ops).nextKey b1 := listenOnce_OO hw hd hl
  have hfin := run_OO later hoo
  have hrun : run Bus.new (ops ++ (now, .call (.listen id et true none none react rt)) :: later)
      = run b1 later := by
    rw [run_append]
    simp only [run, step, step.react1Top, hl]
  rw [hrun]
  have hone := once_at_most_once (ops ++ (now, .call (.listen id et true none none react rt)) :: later)
    (run Bus.new ops).nextKey
  rw [hrun] at hone
  have heq : jobCount (run Bus.new ops).nextKey (run b1 later).deliveries =
      onceCount (run Bus.new ops).nextKey (run b1 later).deliveries := by
    unfold jobCount onceCount
    congr 1
    apply List.filter_congr
    intro d hd
    by_cases hk : d.job == (run Bus.new ops).nextKey
    · have := hfin.2.2 d hd (by simpa using hk)
      simp [hk, this]
    · simp [hk]
  rw [heq]
  exact hone


theorem mem_removeFirst_of_ne {k : Nat} {l l' : List Job} {x : Job}
    (h : removeFirst k l = some l') (hx : x ∈ l) (hk : x.key ≠ k) : x ∈ l' := by
  induction l generalizing l' with
  | nil => simp at hx
  | cons j js ih =>
    simp only [removeFirst] at h
    split at h
    · rename_i hj
      cases h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd (by simpa using hj) hk
      · exact hx
    · cases hr : removeFirst k js with
      | none => simp [hr] at h
      | some r =>
        simp [hr] at h; subst h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih hr hx)

theorem unsub_keeps_others : (HALeanSpec.unsub_keeps_others) := by
  intro b et k x hnd hx hk
  obtain ⟨p, hp, hxp⟩ := hx
  have hnd' := nodup_touch (et := et) hnd
  have hpt : p ∈ b.listeners.touch et := by
    unfold Table.touch
    split
    · exact hp
    · exact List.mem_append_left _ hp
  unfold asyncRemoveListener
  dsimp only
  split
  · exact ⟨p, hpt, hxp⟩
  · rename_i l hr
    by_cases hpe : p.1 = et
    · have hg := get_of_mem hpt hnd'
      rw [hpe] at hg
      rw [get_touch] at hr
      rw [get_touch] at hg
      have hxl : x ∈ l := mem_removeFirst_of_ne hr (by rw [hg]; exact hxp) hk
      have hne : (l.isEmpty && et != MATCH_ALL) = false := by
        cases l with
        | nil => simp at hxl
        | cons _ _ => simp
      simp only [hne, Bool.false_eq_true, ite_false]
      refine ⟨(et, l), ?_, hxl⟩
      simp only [Table.set, List.mem_map]
      exact ⟨p, hpt, by simp [hpe]⟩
    · have hps : p ∈ (b.listeners.touch et).set et l := by
        simp only [Table.set, List.mem_map]
        exact ⟨p, hpt, by simp [hpe]⟩
      split
      · exact ⟨p, List.mem_filter.mpr ⟨hps, by simpa using hpe⟩, hxp⟩
      · exact ⟨p, hps, hxp⟩


theorem unsub_gone_later : (HALeanSpec.unsub_gone) := by
  intro b et k hk honly hnd hone later
  have hg := unsub_gone hk honly hnd hone
  have h := gone_silent (asyncRemoveListener b et k) later k hg
  refine ⟨h.2, ?_⟩
  rw [h.1, (asyncRemoveListener_rstep b et k).1]

theorem snapshot_match_all_literal : 
    (∀ (t : Table) (et : String), et ≠ "homeassistant_close" → et ≠ "state_reported" →
      snapshot t et = t.get et ++ t.get "*") ∧
    (∀ (t : Table) (et : String), et = "homeassistant_close" ∨ et = "state_reported" →
      snapshot t et = t.get et) := by
  constructor
  · intro t et h1 h2
    simp [snapshot, EVENTS_EXCLUDED_FROM_MATCH_ALL, EVENT_HOMEASSISTANT_CLOSE, EVENT_STATE_REPORTED,
      MATCH_ALL, h1, h2]
  · intro t et h
    rcases h with rfl | rfl <;>
      simp [snapshot, EVENTS_EXCLUDED_FROM_MATCH_ALL, EVENT_HOMEASSISTANT_CLOSE, EVENT_STATE_REPORTED]

theorem asyncFire_entry (now : Nat) (b : Bus) (f : FireArgs) (ctx : Option Context)
    (hd : b.dispatching = false) (hl : f.eventType.length ≤ MAX_LENGTH_EVENT_EVENT_TYPE) :
    asyncFire now b f ctx = .ok { drain now MAX_QUEUED_EVENT_DISPATCHES
      (dispatch now { b with dispatching := true, queuedCount := 0 } (mkQueued now f ctx))
      with dispatching := false } := by
  unfold asyncFire
  have : ¬ (f.eventType.length > MAX_LENGTH_EVENT_EVENT_TYPE) := Nat.not_lt.mpr hl
  simp [this, hd]

/-! ### The exact deliveries of a dispatch -/

theorem callListener_effect (now : Nat) (b : Bus) (job : Job) (ev : Event) :
    (callListener now b job ev).1.deliveries =
      { job := job.key, once := job.once, listener := job.listener, event := ev } :: b.deliveries ∧
    (callListener now b job ev).1.onceRemoved = b.onceRemoved := by
  unfold callListener
  dsimp only
  split
  · exact ⟨(runReactions_rstep now ev _ job.react).1, (runReactions_rstep now ev _ job.react).2.1⟩
  · exact ⟨rfl, rfl⟩

/-- What running one listener job records: one delivery (none for an opaque `system` job or a
one-time listener that already ran), and its own one-time registration used up. -/
theorem runJob_effect (now : Nat) (b : Bus) (job : Job) (ev : Event) :
    (runJob now b job ev).1.deliveries =
      (if !job.system && !(job.once && b.onceRemoved.contains job.key)
        then [({ job := job.key, once := job.once, listener := job.listener, event := ev } : Delivery)]
        else []) ++ b.deliveries ∧
    (runJob now b job ev).1.onceRemoved =
      (if !job.system && job.once && !b.onceRemoved.contains job.key
        then job.key :: b.onceRemoved else b.onceRemoved) := by
  unfold runJob
  split
  · rename_i hs; simp [hs]
  split
  · split
    · rename_i hs ho hr
      have hr2 : job.key ∈ b.onceRemoved := by simpa using hr
      simp [hs, ho, hr2]
    · rename_i hs ho hr
      have hr2 : job.key ∉ b.onceRemoved := by simpa using hr
      have h := callListener_effect now
        { asyncRemoveListener b job.eventType job.key with
          onceRemoved := job.key :: (asyncRemoveListener b job.eventType job.key).onceRemoved } job ev
      have hr' := asyncRemoveListener_rstep b job.eventType job.key
      dsimp only at h ⊢
      rw [h.1, h.2, hr'.1, hr'.2.1]
      simp [hs, ho, hr2]
  · rename_i hs ho
    have h := callListener_effect now b job ev
    rw [h.1, h.2]
    simp [hs, ho]

theorem ensureEvent_logs (b : Bus) (q : Queued) (ev? : Option Event) (l : List LogEntry) :
    (ensureEvent { b with logs := l } q ev?).2 = (ensureEvent b q ev?).2 := by
  cases ev? with
  | some ev => rfl
  | none => simp only [ensureEvent, makeEvent]; cases q.context <;> rfl

/-- The dispatch loop delivers to exactly the deliverable listeners of its list, in order, all
with the one event of this dispatch. -/
theorem dispatchLoop_deliveries_exact (now : Nat) (q : Queued) (js : List Job) :
    ∀ (b : Bus) (ev? : Option Event),
    (dispatchLoop now q (b, ev?) js).1.deliveries =
      ((HALean.Core.Hass.deliverable q.data b.onceRemoved js).map
        (fun j => ({ job := j.key, once := j.once, listener := j.listener,
                     event := (ensureEvent b q ev?).2 } : Delivery))).reverse ++ b.deliveries := by
  induction js with
  | nil => intro b ev?; simp [dispatchLoop, Hass.deliverable]
  | cons j js ih =>
    intro b ev?
    cases hf : filterPasses j q.data with
    | error e =>
      simp only [dispatchLoop, Hass.deliverable, hf]
      rw [ih, ensureEvent_logs]
    | ok v =>
      cases v with
      | false =>
        simp only [dispatchLoop, Hass.deliverable, hf]
        rw [ih]
      | true =>
        simp only [dispatchLoop, Hass.deliverable, hf]
        have h0 := ensureEvent_rstep b q ev?
        generalize ensureEvent b q ev? = m at h0 ⊢
        obtain ⟨b0, ev⟩ := m
        dsimp only at h0 ⊢
        have h1 := runJob_effect now b0 j ev
        generalize runJob now b0 j ev = r at h1 ⊢
        obtain ⟨b1, err⟩ := r
        dsimp only at h1 ⊢
        rw [ih, (logJobError_rstep b1 err).1, (logJobError_rstep b1 err).2.1, h1.1, h1.2,
          h0.1, h0.2.1]
        by_cases hc : j.key ∈ b.onceRemoved <;> cases hs : j.system <;> cases ho : j.once <;>
          simp [ensureEvent, hc, hs, ho]

/-- A bus dispatch delivers to exactly the deliverable listeners of the snapshot, in order, one
event. -/
theorem dispatch_deliveries (now : Nat) (b : Bus) (q : Queued) :
    (dispatch now b q).deliveries =
      ((HALean.Core.Hass.deliverable q.data b.onceRemoved (snapshot b.listeners q.eventType)).map
        (fun j => ({ job := j.key, once := j.once, listener := j.listener,
                     event := (makeEvent b q).2 } : Delivery))).reverse ++ b.deliveries :=
  dispatchLoop_deliveries_exact now q _ b none

/-! ### Draining empties the queue -/

/-- Every event added to the queue is counted, and the count stays within the limit. -/
def QStep (b b' : Bus) : Prop :=
  b'.queue.length + b.queuedCount = b.queue.length + b'.queuedCount ∧
  (b.queuedCount ≤ MAX_QUEUED_EVENT_DISPATCHES → b'.queuedCount ≤ MAX_QUEUED_EVENT_DISPATCHES)

theorem QStep.refl (b : Bus) : QStep b b := ⟨rfl, id⟩

theorem QStep.trans {a b c : Bus} (h1 : QStep a b) (h2 : QStep b c) : QStep a c := by
  obtain ⟨h1, h1'⟩ := h1
  obtain ⟨h2, h2'⟩ := h2
  exact ⟨by omega, fun h => h2' (h1' h)⟩

theorem QStep.of_eq {b b' : Bus} (hq : b'.queue = b.queue) (hc : b'.queuedCount = b.queuedCount) :
    QStep b b' := ⟨by rw [hq, hc], by rw [hc]; exact id⟩

theorem asyncRemoveListener_qstep (b : Bus) (et : String) (k : Nat) :
    QStep b (asyncRemoveListener b et k) := by
  unfold asyncRemoveListener
  dsimp only
  split <;> exact QStep.of_eq rfl rfl

theorem listenOp_qstep {b b' : Bus} {id et once filter ri react rt}
    (h : listenOp b id et once filter ri react rt = .ok b') : QStep b b' := by
  unfold listenOp at h
  split at h
  · rename_i b1 h1 heq
    injection h with h; subst h
    obtain ⟨j, hj⟩ := listen_ok heq
    have e1 : b1 = (listenFilterableJob b j).1 := by rw [hj]
    subst e1
    exact QStep.of_eq rfl rfl
  · cases h

theorem unsubOp_qstep {b b' : Bus} {id} (h : unsubOp b id = .ok b') : QStep b b' := by
  unfold unsubOp at h
  split at h
  · cases h
  · injection h with h; subst h; exact asyncRemoveListener_qstep ..

theorem fireNested_qstep (b : Bus) (q : Queued) : QStep b (fireNested b q).1 := by
  unfold fireNested
  split
  · exact QStep.refl b
  · rename_i hlt
    refine ⟨?_, fun _ => ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · show b.queuedCount + 1 ≤ MAX_QUEUED_EVENT_DISPATCHES
      omega

theorem react1_qstep (now : Nat) (ev : Event) (b : Bus) (r : Reaction) :
    QStep b (react1 now ev b r).1 := by
  cases r with
  | fire f =>
    simp only [react1]
    split
    · exact QStep.refl b
    · exact fireNested_qstep ..
  | listen id et once filter ri react rt =>
    simp only [react1]
    split
    · rename_i b' h; exact listenOp_qstep h
    · exact QStep.refl b
  | unsub id =>
    simp only [react1]
    split
    · rename_i b' h; exact unsubOp_qstep h
    · exact QStep.refl b
  | raise e => exact QStep.refl b

theorem runReactions_qstep (now : Nat) (ev : Event) (b : Bus) (rs : List Reaction) :
    QStep b (runReactions now ev b rs).1 := by
  induction rs generalizing b with
  | nil => exact QStep.refl b
  | cons r rs ih =>
    simp only [runReactions]
    have h1 := react1_qstep now ev b r
    split
    · rename_i b' e heq; rw [heq] at h1; exact h1
    · rename_i b' heq; rw [heq] at h1; exact h1.trans (ih b')

theorem callListener_qstep (now : Nat) (b : Bus) (job : Job) (ev : Event) :
    QStep b (callListener now b job ev).1 := by
  unfold callListener
  dsimp only
  split
  · exact (QStep.of_eq rfl rfl).trans (runReactions_qstep now ev _ job.react)
  · exact QStep.of_eq rfl rfl

theorem runJob_qstep (now : Nat) (b : Bus) (job : Job) (ev : Event) :
    QStep b (runJob now b job ev).1 := by
  unfold runJob
  split
  · exact QStep.refl b
  split
  · split
    · exact QStep.refl b
    · exact ((asyncRemoveListener_qstep b job.eventType job.key).trans (QStep.of_eq rfl rfl)).trans
        (callListener_qstep now _ job ev)
  · exact callListener_qstep now b job ev

theorem ensureEvent_qstep (b : Bus) (q : Queued) (ev? : Option Event) :
    QStep b (ensureEvent b q ev?).1 := by
  cases ev? with
  | some ev => exact QStep.refl b
  | none => simp only [ensureEvent, makeEvent]; split <;> exact QStep.of_eq rfl rfl

theorem logJobError_qstep (b : Bus) (err : Option Err) : QStep b (logJobError b err) := by
  cases err with
  | some e => exact QStep.of_eq rfl rfl
  | none => exact QStep.refl b

theorem dispatchLoop_qstep (now : Nat) (q : Queued) (acc : Bus × Option Event) (js : List Job) :
    QStep acc.1 (dispatchLoop now q acc js).1 := by
  induction js generalizing acc with
  | nil => exact QStep.refl _
  | cons j js ih =>
    obtain ⟨b, ev?⟩ := acc
    simp only [dispatchLoop]
    split
    · exact (QStep.of_eq rfl rfl).trans (ih _)
    · exact ih _
    · have h0 := ensureEvent_qstep b q ev?
      generalize ensureEvent b q ev? = m at h0 ⊢
      obtain ⟨b0, ev⟩ := m
      dsimp only at h0 ⊢
      have h1 := runJob_qstep now b0 j ev
      generalize runJob now b0 j ev = r at h1 ⊢
      obtain ⟨b1, err⟩ := r
      dsimp only at h1 ⊢
      exact ((h0.trans h1).trans (logJobError_qstep b1 err)).trans (ih _)

theorem dispatch_qstep (now : Nat) (b : Bus) (q : Queued) : QStep b (dispatch now b q) :=
  dispatchLoop_qstep now q (b, none) _

theorem drain_queue_nil (now n : Nat) (b : Bus)
    (h1 : b.queue.length + MAX_QUEUED_EVENT_DISPATCHES = b.queuedCount + n)
    (h2 : b.queuedCount ≤ MAX_QUEUED_EVENT_DISPATCHES) : (drain now n b).queue = [] := by
  induction n generalizing b with
  | zero =>
    simp only [drain]
    exact List.eq_nil_of_length_eq_zero (by omega)
  | succ n ih =>
    simp only [drain]
    split
    · rename_i heq; exact heq
    · rename_i q0 qs heq
      obtain ⟨hq1, hq2⟩ := dispatch_qstep now { b with queue := qs } q0
      rw [heq] at h1
      simp only [List.length_cons] at h1
      dsimp only at hq1 hq2
      exact ih _ (by omega) (hq2 h2)

/-- A fire from outside a delivery dispatches every event queued meanwhile: the queue is empty
when it returns. -/
theorem asyncFire_queue_nil (now : Nat) (b b' : Bus) (f : FireArgs) (ctx : Option Context)
    (hd : b.dispatching = false) (hq : b.queue = []) (h : asyncFire now b f ctx = .ok b') :
    b'.queue = [] := by
  by_cases hl : f.eventType.length ≤ MAX_LENGTH_EVENT_EVENT_TYPE
  · rw [asyncFire_entry now b f ctx hd hl] at h
    injection h with h; subst h
    obtain ⟨hq1, hq2⟩ := dispatch_qstep now { b with dispatching := true, queuedCount := 0 }
      (mkQueued now f ctx)
    dsimp only at hq1 hq2
    have hq0 : b.queue.length = 0 := by rw [hq]; rfl
    exact drain_queue_nil now _ _ (by omega) (hq2 (Nat.zero_le _))
  · unfold asyncFire at h
    have : f.eventType.length > MAX_LENGTH_EVENT_EVENT_TYPE := Nat.lt_of_not_le hl
    simp [this] at h

end HALean.Core.EventBus
