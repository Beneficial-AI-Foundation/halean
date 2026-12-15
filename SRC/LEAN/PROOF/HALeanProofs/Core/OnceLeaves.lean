/-
  A one-time listener that has received its event is out of the listener table for good
  (`once_leaves_table`).

  Induction over the operations with one invariant, `Big P b`: the bus is well formed, every
  one-time listener in the table (or among the pending jobs `P` of the running dispatch, which
  iterates a snapshot) is stored canonically under its own event type, and every one-time
  listener that has been delivered is `Gone`.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.Core.EventBusProofs
import PROOF.HALeanProofs.Core.Review2EventBus

namespace HALean.Core.EventBus

/-- Key `k` was handed out already and every entry holding it is the entry for `e`. -/
abbrev CK (e : String) (k : Nat) (b : Bus) : Prop := k < b.nextKey ∧ Canon b.listeners e k

/-- Invariant: the bus is well formed; every one-time listener in the table (or among the
pending jobs `P` of the running dispatch) is canonical under its own event type; and every
one-time listener that has been delivered is `Gone`. -/
structure Big (P : Job → Prop) (b : Bus) : Prop where
  wf : WF b
  canon : ∀ x, (InTable x b.listeners ∨ P x) → x.once = true → CK x.eventType x.key b
  gone : ∀ d ∈ b.deliveries, d.once = true → Gone d.job b

theorem big_same {P : Job → Prop} {b b' : Bus} (h : Big P b) (hl : b'.listeners = b.listeners)
    (hn : b'.nextKey = b.nextKey) (hh : b'.handles = b.handles)
    (hd : b'.deliveries = b.deliveries) : Big P b' := by
  obtain ⟨w, c, g⟩ := h
  refine ⟨WF.same w hl hn hh, ?_, ?_⟩
  · intro x hx ho
    rw [hl] at hx
    have := c x hx ho
    unfold CK
    rw [hl, hn]
    exact this
  · intro d hd' ho
    rw [hd] at hd'
    have := g d hd' ho
    unfold Gone at this ⊢
    rw [hl, hn]
    exact this

theorem ck_remove {e : String} {k : Nat} {b : Bus} (e' : String) (k' : Nat) (h : CK e k b) :
    CK e k (asyncRemoveListener b e' k') := by
  unfold asyncRemoveListener
  dsimp only
  split
  · exact ⟨h.1, h.2.touch⟩
  · rename_i l hl
    have hsub := removeFirst_sublist hl
    have hc2 : Canon ((b.listeners.touch e').set e' l) e k :=
      h.2.touch.set (fun x hx _ => hsub.subset hx)
    split
    · exact ⟨h.1, hc2.pop⟩
    · exact ⟨h.1, hc2⟩

theorem ck_listen {e : String} {k : Nat} {b : Bus} (j : Job) (h : CK e k b) :
    CK e k (listenFilterableJob b j).1 := by
  have hk := h.1
  simp only [listenFilterableJob]
  refine ⟨Nat.lt_succ_of_lt h.1, h.2.touch.set ?_⟩
  intro x hx hxk
  rcases List.mem_append.mp hx with hx | hx
  · exact hx
  · simp at hx; subst hx; simp at hxk; omega

theorem big_remove {P : Job → Prop} {b : Bus} (e : String) (k : Nat) (h : Big P b) :
    Big P (asyncRemoveListener b e k) := by
  have hw := asyncRemoveListener_wf b e k h.wf
  have hr := asyncRemoveListener_rstep b e k
  have hn : (asyncRemoveListener b e k).nextKey = b.nextKey := by
    unfold asyncRemoveListener; dsimp only; split <;> rfl
  refine ⟨hw, fun x hx ho => ?_, fun d hd ho => ?_⟩
  · apply ck_remove
    rcases hx with hx | hx
    · rcases hr.2.2.1 x hx with h1 | h1
      · exact h.canon x (.inl h1) ho
      · have := hw.lt x hx; omega
    · exact h.canon x (.inr hx) ho
  · rw [hr.1] at hd; exact (Quiet.of_rstep hr (h.gone d hd ho)).1

theorem big_listen {P : Job → Prop} {b : Bus} (j : Job) (id : String) (h : Big P b) :
    Big P { (listenFilterableJob b j).1 with
      handles := (id, (listenFilterableJob b j).2) :: (listenFilterableJob b j).1.handles } := by
  have hw := listenFilterableJob_wf b j id h.wf
  have hr := listenFilterableJob_rstep b j
  refine ⟨hw, fun x hx ho => ?_, fun d hd ho => ?_⟩
  · have key : InTable x b.listeners ∨ P x → CK x.eventType x.key (listenFilterableJob b j).1 :=
      fun hx => ck_listen j (h.canon x hx ho)
    rcases hx with hx | hx
    · have hx' : InTable x (listenFilterableJob b j).1.listeners := hx
      simp only [listenFilterableJob] at hx'
      rcases inTable_set hx' with hx' | hx'
      · rcases List.mem_append.mp hx' with hx' | hx'
        · exact key (.inl (inTable_touch (inTable_get hx')))
        · simp at hx'; subst hx'
          exact hw.handles _ (List.mem_cons_self ..)
      · exact key (.inl (inTable_touch hx'))
    · exact key (.inr hx)
  · have hd' : d ∈ b.deliveries := hr.1 ▸ hd
    exact (Quiet.of_rstep hr (h.gone d hd' ho)).1

theorem big_listenOp {P : Job → Prop} {b b' : Bus} {id et once filter ri react rt}
    (h : listenOp b id et once filter ri react rt = .ok b') (hb : Big P b) : Big P b' := by
  unfold listenOp at h
  split at h
  · rename_i b1 h1 heq
    injection h with h; subst h
    obtain ⟨j, hj⟩ := listen_ok heq
    have := big_listen j id hb
    rw [hj] at this
    exact this
  · cases h

theorem big_unsubOp {P : Job → Prop} {b b' : Bus} {id} (h : unsubOp b id = .ok b')
    (hb : Big P b) : Big P b' := by
  unfold unsubOp at h
  split at h
  · cases h
  · injection h with h; subst h; exact big_remove _ _ hb

theorem big_fireNested {P : Job → Prop} (b : Bus) (q : Queued) (hb : Big P b) :
    Big P (fireNested b q).1 := by
  unfold fireNested
  split
  · exact hb
  · exact big_same hb rfl rfl rfl rfl

theorem big_react1 {P : Job → Prop} (now : Nat) (ev : Event) (b : Bus) (r : Reaction)
    (hb : Big P b) : Big P (react1 now ev b r).1 := by
  cases r with
  | fire f =>
    simp only [react1]
    split
    · exact hb
    · exact big_fireNested _ _ hb
  | listen id et once filter ri react rt =>
    simp only [react1]
    split
    · rename_i b' h; exact big_listenOp h hb
    · exact hb
  | unsub id =>
    simp only [react1]
    split
    · rename_i b' h; exact big_unsubOp h hb
    · exact hb
  | raise e => exact hb

theorem big_runReactions {P : Job → Prop} (now : Nat) (ev : Event) (b : Bus)
    (rs : List Reaction) (hb : Big P b) : Big P (runReactions now ev b rs).1 := by
  induction rs generalizing b with
  | nil => exact hb
  | cons r rs ih =>
    simp only [runReactions]
    have h1 := big_react1 now ev b r hb
    split
    · rename_i b' e heq; rw [heq] at h1; exact h1
    · rename_i b' heq; rw [heq] at h1; exact ih b' h1

theorem big_callListener {P : Job → Prop} (now : Nat) (b : Bus) (job : Job) (ev : Event)
    (hb : Big P b) (hg : job.once = true → Gone job.key b) :
    Big P (callListener now b job ev).1 := by
  unfold callListener
  dsimp only
  have base : Big P { b with
      deliveries := { job := job.key, once := job.once, listener := job.listener, event := ev } :: b.deliveries,
      received := (job.key, b.receivedOf job.key + 1) :: b.received } := by
    refine ⟨WF.same hb.wf rfl rfl rfl, hb.canon, fun d hd ho => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hg ho
    · exact hb.gone d hd ho
  split
  · exact big_runReactions _ _ _ _ base
  · exact base

theorem big_runJob {P : Job → Prop} (now : Nat) (b : Bus) (job : Job) (ev : Event)
    (hb : Big P b) (hj : job.once = true → CK job.eventType job.key b) :
    Big P (runJob now b job ev).1 := by
  unfold runJob
  split
  · exact hb
  split
  · split
    · exact hb
    · rename_i hs ho hr
      have hg := remove_gone (hj ho).1 (hj ho).2 hb.wf.distinct
      have h1 := big_remove job.eventType job.key hb
      apply big_callListener
      · exact big_same h1 rfl rfl rfl rfl
      · intro _; exact hg
  · rename_i hs ho
    exact big_callListener _ _ _ _ hb (fun h => by simp [h] at ho)

theorem big_ensureEvent {P : Job → Prop} (b : Bus) (q : Queued) (ev? : Option Event)
    (hb : Big P b) : Big P (ensureEvent b q ev?).1 := by
  cases ev? with
  | some ev => exact hb
  | none => simp only [ensureEvent, makeEvent]; split <;> exact big_same hb rfl rfl rfl rfl

theorem big_logJobError {P : Job → Prop} (b : Bus) (err : Option Err) (hb : Big P b) :
    Big P (logJobError b err) := by
  cases err with
  | some e => exact big_same hb rfl rfl rfl rfl
  | none => exact hb

theorem big_dispatchLoop {P : Job → Prop} (now : Nat) (q : Queued) (acc : Bus × Option Event)
    (js : List Job) (hb : Big P acc.1) (hjs : ∀ j ∈ js, P j) :
    Big P (dispatchLoop now q acc js).1 := by
  induction js generalizing acc with
  | nil => exact hb
  | cons j js ih =>
    have hrest : ∀ j ∈ js, P j := fun j' h => hjs j' (List.mem_cons_of_mem _ h)
    have hj : P j := hjs j (List.mem_cons_self ..)
    obtain ⟨b, ev?⟩ := acc
    simp only [dispatchLoop]
    split
    · exact ih _ (big_same hb rfl rfl rfl rfl) hrest
    · exact ih _ hb hrest
    · have h0 := big_ensureEvent b q ev? hb
      generalize ensureEvent b q ev? = m at h0 ⊢
      obtain ⟨b0, ev⟩ := m
      dsimp only
      have h1 := big_runJob now b0 j ev h0 (fun ho => h0.canon j (.inr hj) ho)
      generalize runJob now b0 j ev = r at h1 ⊢
      obtain ⟨b1, err⟩ := r
      exact ih _ (big_logJobError b1 err h1) hrest

theorem big_dispatch (now : Nat) (b : Bus) (q : Queued) (hb : Big (fun _ => False) b) :
    Big (fun _ => False) (dispatch now b q) := by
  have h1 : Big (fun x => x ∈ snapshot b.listeners q.eventType) b :=
    ⟨hb.wf, fun x hx ho => hb.canon x (.inl (hx.elim id inTable_snapshot)) ho, hb.gone⟩
  have h2 := big_dispatchLoop now q (b, none) _ h1 (fun _ h => h)
  exact ⟨h2.wf, fun x hx ho => h2.canon x (hx.elim .inl False.elim) ho, h2.gone⟩

theorem big_drain (now n : Nat) (b : Bus) (hb : Big (fun _ => False) b) :
    Big (fun _ => False) (drain now n b) := by
  induction n generalizing b with
  | zero => exact hb
  | succ n ih =>
    simp only [drain]
    split
    · exact hb
    · exact ih _ (big_dispatch now _ _ (big_same hb rfl rfl rfl rfl))

theorem big_asyncFire {now : Nat} {b b' : Bus} {f : FireArgs} {ctx : Option Context}
    (h : asyncFire now b f ctx = .ok b') (hb : Big (fun _ => False) b) :
    Big (fun _ => False) b' := by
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
        have := big_fireNested b (mkQueued now f ctx) hb
        rw [hq] at this
        exact this
      | some e => cases h
    · injection h with h; subst h
      have h1 := big_drain now MAX_QUEUED_EVENT_DISPATCHES _
        (big_dispatch now { b with dispatching := true, queuedCount := 0 } (mkQueued now f ctx)
          (big_same hb rfl rfl rfl rfl))
      exact big_same h1 rfl rfl rfl rfl

theorem initTable_once (next : Nat) (cs : List (String × Nat)) :
    ∀ x, InTable x (initTable next cs).1 → x.once = false := by
  induction cs generalizing next with
  | nil => exact fun _ ⟨_, hp, _⟩ => by simp [initTable] at hp
  | cons c cs ih =>
    obtain ⟨et, n⟩ := c
    have ih' := ih (next + n)
    simp only [initTable]
    rintro x ⟨p, hp, hx⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨i, _, rfl⟩ := hx
      rfl
    · exact ih' x ⟨p, hp, hx⟩

theorem big_step (now : Nat) (b : Bus) (op : Op) (hb : Big (fun _ => False) b) :
    Big (fun _ => False) (step now b op).1 := by
  cases op with
  | init counts =>
    refine ⟨step_wf now b (.init counts) hb.wf, fun x hx ho => ?_,
      fun d hd ho => (step_quiet (now := now) (.init counts) (hb.gone d hd ho)).1⟩
    rcases hx with hx | hx
    · have := initTable_once b.nextKey counts x hx
      rw [this] at ho; cases ho
    · exact hx.elim
  | listeners => exact hb
  | fire f =>
    simp only [step]
    split
    · rename_i b' h; exact big_asyncFire h hb
    · exact hb
  | call r =>
    simp only [step]
    split
    · rename_i b' h
      cases r with
      | listen => exact big_listenOp h hb
      | unsub => exact big_unsubOp h hb
      | raise => cases h
      | fire => cases h; exact hb
    · exact hb

theorem big_run (b : Bus) (ops : List (Nat × Op)) (hb : Big (fun _ => False) b) :
    Big (fun _ => False) (run b ops) := by
  induction ops generalizing b with
  | nil => exact hb
  | cons op ops ih => exact ih _ (big_step _ _ _ hb)

theorem big_new : Big (fun _ => False) Bus.new := by
  refine ⟨wf_new, ?_, fun _ hd => by simp [Bus.new] at hd⟩
  rintro x (⟨p, hp, hx⟩ | hx) ho
  · simp only [Bus.new, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp at hx
    subst hx; cases ho
  · exact hx.elim

theorem once_leaves_table :
  ∀ (ops : List (Nat × Op)) (k : Nat),
    (∃ d ∈ (run Bus.new ops).deliveries, d.job = k ∧ d.once = true) → Gone k (run Bus.new ops) := by
  rintro ops k ⟨d, hd, rfl, ho⟩
  exact (big_run Bus.new ops big_new).gone d hd ho

/-- A listener registered by a top-level `listen_once`, named by its number: as soon as it has
received any event it is out of the table for good. -/
theorem once_leaves_table_listen (ops : List (Nat × Op)) (now : Nat) (id et : String)
    (react : List Reaction) (rt : Option Nat) (later : List (Nat × Op)) :
    0 < jobCount (run Bus.new ops).nextKey
      (run Bus.new (ops ++ (now, .call (.listen id et true none none react rt)) :: later)).deliveries →
    Gone (run Bus.new ops).nextKey
      (run Bus.new (ops ++ (now, .call (.listen id et true none none react rt)) :: later)) := by
  intro hpos
  have hw : WF (run Bus.new ops) := run_wf Bus.new ops wf_new
  have hd : DJ (run Bus.new ops) := run_DJ ops wf_new DJ_new
  have hex : ∃ b1, listenOp (run Bus.new ops) id et true none none react rt = .ok b1 := by
    cases hl : listenOp (run Bus.new ops) id et true none none react rt with
    | ok b1 => exact ⟨b1, rfl⟩
    | error e =>
      exfalso
      unfold listenOp at hl
      simp only [asyncListenOnce] at hl
      cases hl
  obtain ⟨b1, hl⟩ := hex
  have hfin := run_OO later (listenOnce_OO hw hd hl)
  have hrun : run Bus.new (ops ++ (now, .call (.listen id et true none none react rt)) :: later)
      = run b1 later := by
    rw [run_append]
    simp only [run, step, step.react1Top, hl]
  unfold jobCount at hpos
  obtain ⟨d, hdm⟩ := List.exists_mem_of_length_pos hpos
  obtain ⟨hdm, hk⟩ := List.mem_filter.mp hdm
  have hk' : d.job = (run Bus.new ops).nextKey := by simpa using hk
  refine once_leaves_table _ _ ⟨d, hdm, hk', ?_⟩
  rw [hrun] at hdm
  exact hfin.2.2 d hdm hk'

end HALean.Core.EventBus
