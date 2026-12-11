/-
  Second spec review: a state write delivers its event first, for any context argument, with
  the event's origin and time; the driver's `set` is that action at the core's fuel.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.Core.HassProofs
import PROOF.HALeanProofs.Core.HassSchedProofs

namespace HALean.Core.Hass
open HALean.Core HALean.Core.EventBus

theorem makeEvent_event2 (b : Bus) (q : Queued) :
    (makeEvent b q).2.eventType = q.eventType ∧
    (makeEvent b q).2.data = q.data.getD (Lean.Json.mkObj []) ∧
    (∀ c, q.context = some c → (makeEvent b q).2.context = c) ∧
    (makeEvent b q).2.origin = q.origin ∧ (makeEvent b q).2.timeFiredTimestamp = q.timeFired := by
  unfold makeEvent; cases hq : q.context <;> simp

theorem fireInternal_first2 (n now : Nat) (h : Hass) (q : Queued)
    (hd : h.bus.dispatching = false) (hu : NoUnsup (fireInternal (n + 1) now h q).2.1) :
    ∃ E : Event,
      E.eventType = q.eventType ∧ E.data = q.data.getD (Lean.Json.mkObj []) ∧
      (∀ c, q.context = some c → E.context = c) ∧
      E.origin = q.origin ∧ E.timeFiredTimestamp = q.timeFired ∧
      (deliverable q.data h.bus.onceRemoved (snapshot h.bus.listeners q.eventType)).map
          (fun j => (j.key, j.listener, E)) <+: deliveries (fireInternal (n + 1) now h q).2.1 := by
  simp only [fireInternal, hd, Bool.false_eq_true, ↓reduceIte] at hu ⊢
  have hdl := dispatchLoop_deliveries now q _ n
    { h with bus := { h.bus with dispatching := true, queuedCount := 0 } } none rfl hu.left
  obtain ⟨e1, e2, e3, e4, e5⟩ := makeEvent_event2 { h.bus with dispatching := true, queuedCount := 0 } q
  refine ⟨_, e1, e2, e3, e4, e5, ?_⟩
  rw [deliveries_append, hdl]
  exact List.prefix_append _ _

theorem ctxOr_bus (h : Hass) (c : Option Context) (now : Nat) :
    (h.ctxOr c now).1.bus.dispatching = h.bus.dispatching ∧
    (h.ctxOr c now).1.bus.listeners = h.bus.listeners ∧
    (h.ctxOr c now).1.bus.onceRemoved = h.bus.onceRemoved := by
  cases c <;> simp [Hass.ctxOr, Hass.genContext]

theorem ctxOr_states (h : Hass) (c : Option Context) (now : Nat) :
    (h.ctxOr c now).1.states = h.states := by
  cases c <;> simp [Hass.ctxOr, Hass.genContext]

theorem set_delivers_first_any (n : Nat) (env : Env) (h : Hass) (eid : String)
    (st : HALean.Template.Value) (attrs : Option Lean.Json) (force : Bool) (c : CtxArg)
    (sm : StateMachine) (ev : SMEvent)
    (hd : h.bus.dispatching = false)
    (hs : h.states.asyncSet eid st attrs force (some (h.ctxOr (resolveCtx env c) env.now).2)
      (utcMicrosOfTimestamp (timestampOf env.now)) = .ok (sm, [ev]))
    (hu : NoUnsup (runAction (n + 3) env h (.set eid st attrs force c)).2.1) :
    ∃ E : Event, E.eventType = ev.eventType ∧ E.data = ev.dataJson ∧
      E.context = (h.ctxOr (resolveCtx env c) env.now).2 ∧
      E.origin = .local ∧ E.timeFiredTimestamp = timestampOf env.now ∧
      (deliverable (some ev.dataJson) h.bus.onceRemoved
        (snapshot h.bus.listeners ev.eventType)).map (fun j => (j.key, j.listener, E)) <+:
      deliveries (runAction (n + 3) env h (.set eid st attrs force c)).2.1 := by
  have hcb := ctxOr_bus h (resolveCtx env c) env.now
  obtain ⟨hc1, hc2, hc3⟩ := hcb
  simp only [runAction, ctxOr_states, hs, List.map_cons, List.map_nil] at hu ⊢
  generalize hh : ({ (h.ctxOr (resolveCtx env c) env.now).1 with states := sm } : Hass) = h' at hu ⊢
  have hb : h'.bus = (h.ctxOr (resolveCtx env c) env.now).1.bus := by rw [← hh]
  have hd' : h'.bus.dispatching = false := by rw [hb, hc1]; exact hd
  simp only [fireList] at hu ⊢
  split at hu
  · rename_i e he
    simp only [he] at hu ⊢
    obtain ⟨E, e1, e2, e3, e4, e5, e6⟩ := fireInternal_first2 (n + 1 - 1) env.now h' _ hd' hu
    refine ⟨E, e1, by simpa [smQueued] using e2, e3 _ (by simp [smQueued]), by simpa [smQueued] using e4,
      by simpa [smQueued] using e5, ?_⟩
    rw [hb, hc2, hc3] at e6
    simpa [smQueued] using e6
  · rename_i he
    simp only [he] at hu ⊢
    obtain ⟨E, e1, e2, e3, e4, e5, e6⟩ := fireInternal_first2 (n + 1 - 1) env.now h' _ hd' hu.left
    refine ⟨E, e1, by simpa [smQueued] using e2, e3 _ (by simp [smQueued]), by simpa [smQueued] using e4,
      by simpa [smQueued] using e5, ?_⟩
    rw [deliveries_append]
    rw [hb, hc2, hc3] at e6
    exact (by simpa [smQueued] using e6 : _ <+: _).trans (List.prefix_append _ _)


theorem runAction_set_not_susp (n : Nat) (env : Env) (h : Hass) (eid : String)
    (st : HALean.Template.Value) (attrs : Option Lean.Json) (force : Bool) (c : CtxArg)
    (w : Wait) (k : List Frame) :
    (runAction (n + 1) env h (.set eid st attrs force c)).2.2 ≠ .susp w k := by
  simp only [runAction]
  split
  · split <;> intro hh <;> cases hh
  · intro hh
    split at hh <;> cases hh

theorem drive_not_susp (now : Nat) (r : Hass × Out × Res) (hr : ∀ w k, r.2.2 ≠ .susp w k) :
    (drive now r).1 = r.1 ∧ (drive now r).2.1 = r.2.1 := by
  unfold drive
  cases hh : r.2.2 with
  | ok v => simp
  | err e => simp
  | susp w k => exact absurd hh (hr w k)

theorem step_set (now : Nat) (h : Hass) (eid : String) (st : HALean.Template.Value)
    (attrs : Option Lean.Json) (force : Bool) (c : CtxArg) :
    (step now h (.act (.set eid st attrs force c))).1 = (runAction FUEL { now } h (.set eid st attrs force c)).1 ∧
    (step now h (.act (.set eid st attrs force c))).2.1 = (runAction FUEL { now } h (.set eid st attrs force c)).2.1 := by
  have hn : ∀ w k, (runAction FUEL { now } h (.set eid st attrs force c)).2.2 ≠ .susp w k :=
    fun w k => runAction_set_not_susp 999999 { now } h eid st attrs force c w k
  have := drive_not_susp now _ hn
  simp only [step]
  exact this

end HALean.Core.Hass
