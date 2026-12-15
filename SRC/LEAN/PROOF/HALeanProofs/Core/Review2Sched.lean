/-
  Second spec review: the event loop's FIFO order stated on `runLoop`, and
  `async_block_till_done` returns when there is nothing to wait for.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.Core.HassSchedProofs

namespace HALean.Core.Hass
open HALean.Core HALean.Core.EventBus

theorem runLoop_head (n now : Nat) (h : Hass) (acc : Out) (x : Handle) (rest : List Handle)
    (hr : h.ready = x :: rest) (hx : x ≠ .step 0) :
    runLoop (n + 1) now h acc =
      runLoop n now (runHandle FUEL now { h with ready := rest } x).1
        ((runHandle FUEL now { h with ready := rest } x).2.reverse ++ acc) := by
  cases x with
  | step t =>
    cases t with
    | zero => exact absurd rfl hx
    | succ t => simp [runLoop, hr]
  | done t => simp [runLoop, hr]
  | onc t => simp [runLoop, hr]

theorem runHandle_fifo_loop : (HALeanSpec.runHandle_fifo) := by
  intro n now h acc x rest hr hx
  obtain ⟨added, ha⟩ := runHandle_fifo FUEL now h x rest
  exact ⟨(runHandle FUEL now { h with ready := rest } x).1,
    (runHandle FUEL now { h with ready := rest } x).2.reverse ++ acc, added, ha,
    runLoop_head n now h acc x rest hr hx⟩

theorem park_ready_ext (h : Hass) (t : Nat) (w : Wait) : ∃ extra, (h.park t w).ready = h.ready ++ extra := by
  cases w with
  | soon => exact ⟨[.step t], rfl⟩
  | fut f =>
    cases hf : h.futOf f with
    | pending ws => exact ⟨[], by simp [Hass.park, hf, Hass.setFut]⟩
    | done => exact ⟨[.step t], by simp [Hass.park, hf, Hass.enqueue]⟩
  | round => exact ⟨[], by simp [Hass.park]⟩


/-- Parking the main task keeps its frames and queues its own step, or adds it to the waiters of
the future it awaits. -/
theorem parkMainParks_holds : ParkMainParks parkMain := by
  intro h w k
  refine ⟨?_, ?_, ?_⟩
  · cases w with
    | soon => rfl
    | fut f =>
      cases hf : ({ h with mainCont := k } : Hass).futOf f with
      | pending ws => simp [parkMain, Hass.park, hf, Hass.setFut]
      | done => simp [parkMain, Hass.park, hf, Hass.enqueue]
    | round => rfl
  · rintro rfl; rfl
  · rintro f ws rfl hf
    have hf' : ({ h with mainCont := k } : Hass).futOf f = .pending ws := hf
    unfold parkMain Hass.park
    simp only [hf']
    simp [Hass.setFut, Hass.futOf]

theorem resume_main_fifo_loop : (HALeanSpec.resume_main_fifo) := by
  refine ⟨?_, parkMainParks_holds⟩
  intro n now h acc rest hr
  have hpre := resume_main_fifo FUEL now h rest
  generalize hres : resume FUEL now { h with ready := rest, mainCont := [] } h.mainCont (.ok .none) = r at hpre ⊢
  obtain ⟨t, ht⟩ := hpre
  have hl : ∀ m, runLoop (m + 1) now h acc = match r.2.2 with
      | .ok v => (r.1, (r.2.1.reverse ++ acc).reverse, .ok v)
      | .err e => (r.1, (r.2.1.reverse ++ acc).reverse, .error e)
      | .susp w k => runLoop m now (parkMain r.1 w k) (r.2.1.reverse ++ acc) := by
    intro m
    simp only [runLoop, hr, hres]
    rfl
  obtain ⟨r1, o1, r2⟩ := r
  cases r2 with
  | ok v =>
    right
    exact ⟨fun w k hh => (by cases hh), fun m => (by rw [hl m]), ⟨t, ht⟩⟩
  | err e =>
    right
    exact ⟨fun w k hh => (by cases hh), fun m => (by rw [hl m]), ⟨t, ht⟩⟩
  | susp w k =>
    left
    obtain ⟨extra, he⟩ := park_ready_ext ({ r1 with mainCont := k } : Hass) 0 w
    refine ⟨w, k, t ++ extra, rfl, ?_, hl n⟩
    show (parkMain r1 w k).ready = rest ++ (t ++ extra)
    unfold parkMain
    rw [he]
    show r1.ready ++ extra = rest ++ (t ++ extra)
    rw [← ht, List.append_assoc]


theorem loop_idle (m now : Nat) (h : Hass) (acc : Out) (ht : h.tasks = []) (hr : h.ready = []) :
    ∃ h' o v, runLoop (m + 1) now (parkMain h .soon [.btdCheck]) acc = (h', o, .ok v) := by
  have hp : (parkMain h .soon [.btdCheck]).ready = [.step 0] := by
    simp [parkMain, Hass.park, Hass.enqueue, hr]
  have hm : (parkMain h .soon [.btdCheck]).mainCont = [.btdCheck] := rfl
  have ht' : (parkMain h .soon [.btdCheck]).tasks = [] := ht
  simp only [runLoop, hp]
  simp only [hm, resume, endRound, ht', List.filter_nil, List.filterMap_nil, List.length_nil,
    List.map_nil, List.any_nil]
  exact ⟨_, _, _, rfl⟩

theorem blockTillDone_returns_idle_loop : (HALeanSpec.blockTillDone_returns_idle) := by
  intro now h ht hr
  obtain ⟨h', o, v, hl⟩ := loop_idle 99999 now h ([] : Out).reverse ht hr
  refine ⟨h', o, .value v, ?_⟩
  have hF : LOOP_FUEL = 99999 + 1 := rfl
  simp only [step, drive]
  rw [hF, hl]
  rfl

end HALean.Core.Hass
