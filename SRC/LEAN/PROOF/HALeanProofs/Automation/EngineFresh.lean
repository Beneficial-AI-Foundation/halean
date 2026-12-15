/-
  A finished run leaves the run list for good.

  `Fresh k e`: no live run has id `k`, and `k` was already handed out, so no new run gets it.
  Every run handler keeps `Fresh k` (the same walk over the handlers as `EngineBound.lean` does
  for the run bound), and `finishRun` on a top-level run establishes it for that run's id right
  after `removeRun`, so nothing it does afterwards (answering the caller, releasing the queue,
  driving the next run) brings the run back.
-/
import PROOF.HALeanProofs.Automation.EngineBound
import Lean.Elab.Tactic.Basic
open Lean

namespace HALean.Automation

/-- No live run has id `k`, and `k` was already handed out (so no new run gets it). -/
def Fresh (k : Nat) (e : Engine) : Prop :=
  e.scripts = [] ∧ (∀ x ∈ e.runs, x.id ≠ k) ∧ k < e.nextRunId

@[irreducible] def FPres (k : Nat) {α : Type} (m : EM α) : Prop :=
  ∀ s, Fresh k s.1 → Fresh k (m.run s).2.1

theorem Fresh.upd {k : Nat} {e e' : Engine} (h : Fresh k e) (hr : e'.runs = e.runs)
    (hn : e'.nextRunId = e.nextRunId) (hs : e'.scripts = e.scripts) : Fresh k e' :=
  ⟨hs.trans h.1, by rw [hr]; exact h.2.1, by rw [hn]; exact h.2.2⟩

theorem Fresh.replaceRun {k : Nat} {e : Engine} (h : Fresh k e) (r : Run) : Fresh k (replaceRun e r) := by
  refine ⟨h.1, ?_, h.2.2⟩
  intro x hx
  simp only [HALean.Automation.replaceRun, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  split
  · rename_i he
    have : y.id = r.id := by simpa using he
    show r.id ≠ k
    rw [← this]; exact h.2.1 y hy
  · exact h.2.1 y hy

theorem Fresh.removeRun {k : Nat} {e : Engine} (h : Fresh k e) (id : Nat) : Fresh k (removeRun e id) := by
  refine ⟨(removeRun_rest e id).2.2.2.2.2.2.2.2.trans h.1, ?_, by rw [(removeRun_rest e id).2.2.2.1]; exact h.2.2⟩
  intro x hx
  rw [removeRun_runs] at hx
  exact h.2.1 x (List.mem_filter.mp hx).1

theorem Fresh.cleanupWait {k : Nat} {e : Engine} (h : Fresh k e) (rid : Nat) : Fresh k (cleanupWait e rid) :=
  h.upd rfl rfl rfl

theorem Fresh.syncFamily {k : Nat} {e : Engine} (h : Fresh k e) (r : Run) : Fresh k (syncFamily e r) := by
  refine ⟨(syncFamily_scripts e r).trans h.1, ?_, by rw [(syncFamily_rest e r).2.2.2.2.2.2.1]; exact h.2.2⟩
  intro x hx
  unfold HALean.Automation.syncFamily at hx
  simp only at hx
  split at hx
  · exact h.2.1 x hx
  · simp only [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    split
    · exact h.2.1 y hy
    · exact h.2.1 y hy

theorem Fresh.mk {k : Nat} {e : Engine} (h : Fresh k e) {st now pend armed nci npi ls tt lt per wt wk ps loc sun te sg hs mr} :
    Fresh k ⟨e.automations, st, now, pend, armed, e.runs, e.nextRunId, nci, npi, ls, tt, lt, per, wt, wk, ps, loc, sun,
      te, e.scripts, sg, hs, mr⟩ :=
  h.upd rfl rfl rfl

open Lean Elab Tactic Meta in
elab "guard_fresh_head" f:ident : tactic => do
  let n ← realizeGlobalConstNoOverloadWithInfo f
  let t ← instantiateMVars (← getMainTarget)
  match t.getAppFnArgs with
  | (``Fresh, #[_, x]) => unless x.consumeMData.isAppOf n do throwError "other head"
  | _ => throwError "not Fresh"

theorem Fresh.let_ {k : Nat} {α : Type} {v : α} {f : α → Engine} (h : Fresh k (f v)) : Fresh k (let x := v; f x) := h

open Lean Elab Tactic Meta in
elab "guard_fresh_let" : tactic => do
  let t ← instantiateMVars (← getMainTarget)
  match t.getAppFnArgs with
  | (``Fresh, #[_, x]) => unless x.consumeMData.isLet do throwError "not a let"
  | _ => throwError "not Fresh"

syntax "fresh_tac" : tactic
macro_rules
  | `(tactic| fresh_tac) => `(tactic| first
    | assumption
    | (guard_fresh_let; apply Fresh.let_; fresh_tac)
    | (guard_fresh_head Engine.mk; refine Fresh.mk ?_; fresh_tac)
    | (guard_fresh_head replaceRun; refine Fresh.replaceRun ?_ _; fresh_tac)
    | (guard_fresh_head removeRun; refine Fresh.removeRun ?_ _; fresh_tac)
    | (guard_fresh_head cleanupWait; refine Fresh.cleanupWait ?_ _; fresh_tac)
    | (guard_fresh_head syncFamily; refine Fresh.syncFamily ?_ _; fresh_tac))

section
variable {k : Nat}

theorem FPres.pure {α : Type} (x : α) : FPres k (pure x : EM α) := by unfold FPres; exact fun _ h => h

theorem FPres.bind {α β : Type} {m : EM α} {f : α → EM β} (hm : FPres k m) (hf : ∀ x, FPres k (f x)) :
    FPres k (m >>= f) := by
  unfold FPres at *; exact fun s h => hf _ _ (hm s h)

theorem FPres.getE_bind {β : Type} {f : Engine → EM β} (hf : ∀ e, Fresh k e → FPres k (f e)) :
    FPres k (getE >>= f) := by
  unfold FPres at *; exact fun s h => hf s.1 h s h

theorem FPres.getE : FPres k getE := by unfold FPres; exact fun _ h => h

theorem FPres.setE {e : Engine} (h : Fresh k e) : FPres k (setE e) := by unfold FPres; exact fun _ _ => h

theorem FPres.emit (cs : List Cmd) : FPres k (emit cs) := by unfold FPres; exact fun _ h => h

theorem FPres.forIn {α β : Type} (xs : List α) (b : β) {f : α → β → EM (ForInStep β)}
    (hf : ∀ x b, FPres k (f x b)) : FPres k (forIn xs b f) := by
  induction xs generalizing b with
  | nil => exact FPres.pure b
  | cons x xs ih =>
    simp only [List.forIn_cons]
    refine FPres.bind (hf x b) fun r => ?_
    cases r with
    | done b' => exact FPres.pure b'
    | yield b' => exact ih b'

theorem FPres.let_ {α β : Type} {v : α} {f : α → EM β} (h : FPres k (f v)) :
    FPres k (let x := v; f x) := h
end

open Lean Elab Tactic Meta in
elab "fpres_step" : tactic => do
  let t ← instantiateMVars (← getMainTarget)
  if t.isForall then evalTactic (← `(tactic| intro _)); return
  let some m := (match t.getAppFnArgs with
    | (``FPres, #[_, _, m]) => some m
    | _ => none) | throwError "not FPres"
  let m := m.consumeMData.headBeta
  if m.isLet then evalTactic (← `(tactic| apply FPres.let_)); return
  let fn := m.getAppFn.consumeMData
  if let .const n _ := fn then
    if n == ``Bind.bind then
      let args := m.getAppArgs
      if args.size == 6 && args[4]!.isConstOf ``getE then
        evalTactic (← `(tactic| (apply FPres.getE_bind; intro _ _)))
      else evalTactic (← `(tactic| apply FPres.bind))
      return
    if n == ``Pure.pure then evalTactic (← `(tactic| exact FPres.pure _)); return
    if n == ``emit then evalTactic (← `(tactic| exact FPres.emit _)); return
    if n == ``getE then evalTactic (← `(tactic| exact FPres.getE)); return
    if n == ``setE then evalTactic (← `(tactic| (apply FPres.setE; fresh_tac))); return
    if n == ``ForIn.forIn then evalTactic (← `(tactic| apply FPres.forIn)); return
    if n == ``ite || n == ``dite || (← isMatcher n) then evalTactic (← `(tactic| split)); return
  if fn.isFVar then
    evalTactic (← `(tactic| (dsimp only; skip))); return
  throwError "fpres_step: unknown program head"

syntax "fpres" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| fpres) => `(tactic| fpres [])
  | `(tactic| fpres [$ls,*]) => `(tactic| repeat' (first
    | fpres_step
    $[| (apply $ls)]*))

structure HFPres (k : Nat) (h : Handlers) : Prop where
  drive : ∀ r, FPres k (h.drive r)
  finishRun : ∀ r x, FPres k (h.finishRun r x)
  releaseQueue : ∀ ai, FPres k (h.releaseQueue ai)
  finishBranch : ∀ p c x, FPres k (h.finishBranch p c x)
  answer : ∀ c x, FPres k (h.answer c x)
  continueNow : ∀ c, FPres k (h.continueNow c)
  stopRun : ∀ id b, FPres k (h.stopRun id b)
  cancelRun : ∀ id, FPres k (h.cancelRun id)
  startScript : ∀ ai vs c st, FPres k (h.startScript ai vs c st)
  callLocal : ∀ c ops, FPres k (h.callLocal c ops)

theorem FPres.writeEntity {k : Nat} (ai : Nat) : FPres k (writeEntity ai) := by
  unfold HALean.Automation.writeEntity; fpres

theorem FPres.setupWait {k : Nat} (r : Run) (t : Template.Tmpl) : FPres k (setupWait r t) := by
  unfold HALean.Automation.setupWait; fpres

theorem FPres.updateTimeEntity {k : Nat} (o : Owner) (idx : Nat) (eid : String) (off : Int)
    (new : Option EntityState) : FPres k (updateTimeEntity o idx eid off new) := by
  unfold HALean.Automation.updateTimeEntity; fpres

theorem FPres.attachTriggers {k : Nat} (o : Owner) (trigs : List Trigger) : FPres k (attachTriggers o trigs) := by
  unfold HALean.Automation.attachTriggers; fpres [FPres.updateTimeEntity]

theorem HFPres.out {k : Nat} : HFPres k Handlers.out := by
  constructor <;> intros <;> simp only [Handlers.out] <;> fpres

attribute [local irreducible] HALean.Automation.exec

section
variable {k : Nat} {h : Handlers} (hh : HFPres k h)
include hh

theorem FPres.finishRunH (r : Run) (x : RunEnd) : FPres k (finishRunH h r x) := by
  unfold HALean.Automation.finishRunH
  fpres [hh.finishBranch, hh.answer, hh.releaseQueue, FPres.writeEntity]

theorem FPres.releaseQueueH (ai : Nat) : FPres k (releaseQueueH h ai) := by
  unfold HALean.Automation.releaseQueueH; fpres [hh.drive]

theorem FPres.finishBranchH (p c : Nat) (x : RunEnd) : FPres k (finishBranchH h p c x) := by
  unfold HALean.Automation.finishBranchH; fpres [hh.finishRun]

theorem FPres.answerH (c : Caller) (x : CallRes) : FPres k (answerH h c x) := by
  unfold HALean.Automation.answerH; fpres [hh.finishRun, hh.cancelRun]

theorem FPres.continueNowH (c : Caller) : FPres k (continueNowH h c) := by
  unfold HALean.Automation.continueNowH; fpres [hh.drive]

theorem FPres.stopRunH (id : Nat) (b : Bool) : FPres k (stopRunH h id b) := by
  unfold HALean.Automation.stopRunH
  fpres [hh.stopRun, hh.answer, hh.releaseQueue, FPres.writeEntity]

theorem FPres.cancelRunH (id : Nat) : FPres k (cancelRunH h id) := by
  unfold HALean.Automation.cancelRunH
  fpres [hh.finishBranch, hh.answer, hh.releaseQueue, FPres.writeEntity]

theorem FPres.callLocalH (c : Caller) (ops : List HALean.Script.LocalOp) : FPres k (callLocalH h c ops) := by
  unfold HALean.Automation.callLocalH
  fpres [hh.stopRun, hh.answer, hh.startScript, hh.continueNow, FPres.writeEntity]

omit hh in
theorem FPres.startScriptH (ai : Nat) (vs : List (String × Template.Value)) (c : Option Caller)
    (st : List Nat) : FPres k (startScriptH h ai vs c st) := by
  unfold HALean.Automation.startScriptH
  apply FPres.getE_bind
  intro e he
  split
  · rename_i heq
    simp only [he.1, List.getElem?_nil, Prod.mk.injEq, reduceCtorEq, and_false] at heq
  · exact FPres.pure _

theorem FPres.driveH (r : Run) : FPres k (driveH h r) := by
  unfold HALean.Automation.driveH
  apply FPres.getE_bind
  intro e he
  generalize exec { env := e.condEnv, nextCallId := e.nextCallId } r = out
  obtain ⟨res, cmds, ctx⟩ := out
  cases res with
  | spawn r' branches coe =>
    dsimp only
    refine FPres.bind (FPres.setE ((Fresh.mk he).syncFamily _)) fun _ => ?_
    refine FPres.bind (FPres.emit _) fun _ => ?_
    apply FPres.getE_bind
    intro e1 he1
    apply FPres.setE
    have h2 := he1.replaceRun { r' with wait := .joinPar (List.range' e1.nextRunId branches.length) [] coe }
    refine ⟨h2.1, ?_, Nat.lt_of_lt_of_le h2.2.2 (Nat.le_add_right _ _)⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h2.2.1 x hx
    · simp only [List.mem_map] at hx
      obtain ⟨⟨b, id⟩, hm, rfl⟩ := hx
      have hid := (List.of_mem_zip hm).2
      have hge : e1.nextRunId ≤ id := (List.mem_range'_1.mp hid).1
      have hlt : k < e1.nextRunId := he1.2.2
      show id ≠ k
      omega
  | blocked r' =>
    dsimp only
    fpres [hh.callLocal, FPres.setupWait, FPres.attachTriggers]
  | done r' x =>
    dsimp only
    refine FPres.bind (FPres.setE ((Fresh.mk he).syncFamily _)) fun _ => ?_
    refine FPres.bind (FPres.emit _) fun _ => ?_
    exact hh.finishRun _ _

end

theorem HFPres.next {k : Nat} {h : Handlers} (hh : HFPres k h) : HFPres k h.next where
  drive := FPres.driveH hh
  finishRun := FPres.finishRunH hh
  releaseQueue := FPres.releaseQueueH hh
  finishBranch := FPres.finishBranchH hh
  answer := FPres.answerH hh
  continueNow := FPres.continueNowH hh
  stopRun := FPres.stopRunH hh
  cancelRun := FPres.cancelRunH hh
  startScript := FPres.startScriptH
  callLocal := FPres.callLocalH hh

theorem HFPres.handlers {k : Nat} : ∀ n, HFPres k (handlers n)
  | 0 => HFPres.out
  | n + 1 => (HFPres.handlers n).next

theorem familyOf_self (e : Engine) (id : Nat) : id ∈ familyOf e id := by
  unfold familyOf familyOfF
  exact List.mem_cons_self

/-- Once a top-level run is taken out, its id is fresh. -/
theorem fresh_afterRemove {e : Engine} (hs : e.scripts = []) (r : Run) (hlt : r.id < e.nextRunId) :
    Fresh r.id (removeRun e r.id) := by
  refine ⟨(removeRun_rest e r.id).2.2.2.2.2.2.2.2.trans hs, ?_, by rw [(removeRun_rest e r.id).2.2.2.1]; exact hlt⟩
  intro x hx heq
  rw [removeRun_runs] at hx
  have := (List.mem_filter.mp hx).2
  rw [heq] at this
  simp [familyOf_self] at this

theorem finished_run_removed :
  1 ≤ ENGINE_FUEL →
  ∀ (e : Engine) (acc : List Cmd) (r : Run) (end_ : RunEnd),
    e.scripts = [] → (∀ x ∈ e.runs, x.id < e.nextRunId) → r ∈ e.runs → r.parent = none →
    ∀ x ∈ (((finishRun r end_).run (e, acc)).2.1).runs, x.id ≠ r.id := by
  intro hf e acc r end_ hs hids hr hp
  obtain ⟨n, hn⟩ : ∃ n, ENGINE_FUEL = n + 1 := ⟨ENGINE_FUEL - 1, by omega⟩
  have hh : HFPres r.id (handlers n) := HFPres.handlers n
  have hfr : finishRun r end_ = finishRunH (handlers n) r end_ := by
    unfold finishRun engine; rw [hn]; rfl
  rw [hfr]
  have hrest : ∀ (m : EM Unit), FPres r.id m → ∀ acc', ∀ x ∈ ((m.run (removeRun e r.id, acc')).2.1).runs, x.id ≠ r.id := by
    intro m hm acc'
    unfold FPres at hm
    exact (hm (removeRun e r.id, acc') (fresh_afterRemove hs r (hids r hr))).2.1
  have ht : ∀ res : CallRes, FPres r.id (do
      writeEntity r.autoIdx
      match r.caller with
        | some c => do
          (handlers n).answer c res
          (handlers n).releaseQueue r.autoIdx
        | _ => (handlers n).releaseQueue r.autoIdx : EM Unit) := by
    intro res
    fpres [hh.answer, hh.releaseQueue, FPres.writeEntity]
  unfold HALean.Automation.finishRunH
  simp only [hp]
  cases end_ with
  | error kd m => exact fun x hx => hrest _ (ht (.err kd m)) _ x hx
  | aborted m => exact fun x hx => hrest _ (ht (.ok .none)) _ x hx
  | conditionFailed => exact fun x hx => hrest _ (ht (.ok .none)) _ x hx
  | finished => exact fun x hx => hrest _ (ht (.ok .none)) _ x hx
  | stopped why resp => exact fun x hx => hrest _ (ht (.ok resp)) _ x hx
end HALean.Automation
