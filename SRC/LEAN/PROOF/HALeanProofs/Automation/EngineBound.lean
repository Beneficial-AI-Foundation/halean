/-
  An engine-wide bound on live runs (HALean/Automation/Engine.lean).

  For an engine with no script entities, started by `.init` with automations
  whose `max` is at least 1, after any sequence of inputs:
  * a `single` or `restart` automation has at most one live run;
  * a `queued` or `parallel` automation has at most `max` live runs
    (running or queued; `parallel` branches are not runs of the automation).

  The proof is an invariant: `Inv e` (no scripts, and every automation within
  its bound) holds after every handler, every timer loop and every input.
  `Pres m` says that `m` keeps `Inv`. Only `triggerAutomation` adds runs of an
  automation (`startScript` does too, but has nothing to start without
  script entities), and its admission (`admit`) keeps the bound.
-/
import PROOF.HALeanProofs.Automation.EngineSpec2
import CODE.HALean.Automation.Protocol
import Lean.Elab.Tactic.Basic
import SPEC.HALeanSpec.Definitions.Engine
open Lean

namespace HALean.Automation

/-! ## The invariant under state operations -/

theorem Inv.mono {e e' : Engine} (h : Inv e) (ha : e'.automations = e.automations)
    (hs : e'.scripts = e.scripts) (hr : ∀ ai, (runsOf e' ai).length ≤ (runsOf e ai).length) :
    Inv e' := by
  refine ⟨hs.trans h.1, fun ai a hai => ?_⟩
  rw [ha] at hai
  obtain ⟨h1, h2⟩ := h.2 ai a hai
  exact ⟨h1, Nat.le_trans (hr ai) h2⟩

/-- An update that keeps runs, automations and scripts (any record update
of the other fields). -/
theorem Inv.upd {e e' : Engine} (h : Inv e) (hr : e'.runs = e.runs)
    (ha : e'.automations = e.automations) (hs : e'.scripts = e.scripts) : Inv e' :=
  h.mono ha hs fun ai => by simp only [runsOf, hr]; exact Nat.le_refl _

theorem Inv.replaceRun {e : Engine} (h : Inv e) (r : Run) : Inv (replaceRun e r) :=
  h.mono rfl rfl fun ai => by rw [replaceRun_runsOf_length]; exact Nat.le_refl _

theorem Inv.removeRun {e : Engine} (h : Inv e) (id : Nat) : Inv (removeRun e id) :=
  h.mono (removeRun_rest e id).1 (removeRun_rest e id).2.2.2.2.2.2.2.2 fun ai =>
    removeRun_runsOf_le e id ai

theorem Inv.cleanupWait {e : Engine} (h : Inv e) (rid : Nat) : Inv (cleanupWait e rid) :=
  h.upd rfl rfl rfl

theorem syncFamily_scripts (e : Engine) (r : Run) : (syncFamily e r).scripts = e.scripts := by
  unfold syncFamily; simp only; split <;> rfl

theorem Inv.syncFamily {e : Engine} (h : Inv e) (r : Run) : Inv (syncFamily e r) :=
  h.mono (syncFamily_rest e r).1 (syncFamily_scripts e r) fun ai => by
    rw [syncFamily_runsOf_length]; exact Nat.le_refl _

/-- New `parallel` branches (each has a parent) are not runs of an automation. -/
theorem Inv.branches {e e' : Engine} (h : Inv e) (kids : List Run)
    (hr : e'.runs = e.runs ++ kids) (ha : e'.automations = e.automations)
    (hs : e'.scripts = e.scripts) (hp : ∀ k ∈ kids, k.parent ≠ none) : Inv e' :=
  h.mono ha hs fun ai => by
    have := runsOf_append_branches e kids ai hp
    simp only [runsOf] at this ⊢
    rw [hr, this]; exact Nat.le_refl _

/-- A record update of anything but runs, automations and scripts. -/
theorem Inv.mk {e : Engine} (h : Inv e) {st now pend armed nri nci npi ls tt lt per wt wk ps loc sun te sg hs mr} :
    Inv ⟨e.automations, st, now, pend, armed, e.runs, nri, nci, npi, ls, tt, lt, per, wt, wk, ps, loc, sun,
      te, e.scripts, sg, hs, mr⟩ :=
  h.upd rfl rfl rfl

/-- A record update that adds `parallel` branches. -/
theorem Inv.mkBranches {e : Engine} (h : Inv e) {kids : List Run} (hp : ∀ k ∈ kids, k.parent ≠ none)
    {st now pend armed nri nci npi ls tt lt per wt wk ps loc sun te sg hs mr} :
    Inv ⟨e.automations, st, now, pend, armed, e.runs ++ kids, nri, nci, npi, ls, tt, lt, per, wt, wk, ps, loc,
      sun, te, e.scripts, sg, hs, mr⟩ :=
  h.branches kids rfl rfl rfl hp

open Lean Elab Tactic Meta in
/-- Succeeds when the goal is `Inv X` with `X` an application of `f`. -/
elab "guard_inv_head" f:ident : tactic => do
  let n ← realizeGlobalConstNoOverloadWithInfo f
  let t ← instantiateMVars (← getMainTarget)
  match t.getAppFnArgs with
  | (``Inv, #[x]) => unless x.consumeMData.isAppOf n do throwError "other head"
  | _ => throwError "not Inv"

theorem Inv.let_ {α : Type} {v : α} {f : α → Engine} (h : Inv (f v)) : Inv (let x := v; f x) := h

open Lean Elab Tactic Meta in
/-- Succeeds when the goal is `Inv X` with `X` a `let`. -/
elab "guard_inv_let" : tactic => do
  let t ← instantiateMVars (← getMainTarget)
  match t.getAppFnArgs with
  | (``Inv, #[x]) => unless x.consumeMData.isLet do throwError "not a let"
  | _ => throwError "not Inv"

/-- Proves `Inv X` from a hypothesis `Inv e`, `X` built from `e` by the
engine's state operations and record updates. -/
syntax "inv_tac" : tactic
macro_rules
  | `(tactic| inv_tac) => `(tactic| first
    | assumption
    | (guard_inv_let; apply Inv.let_; inv_tac)
    | (guard_inv_head Engine.mk; first
        | (refine Inv.mk ?_; inv_tac)
        | (refine Inv.mkBranches ?_ ?_; inv_tac
           -- the new runs are `parallel` branches
           intro k hk; simp only [List.mem_map] at hk; obtain ⟨_, _, rfl⟩ := hk; simp))
    | (guard_inv_head replaceRun; refine Inv.replaceRun ?_ _; inv_tac)
    | (guard_inv_head removeRun; refine Inv.removeRun ?_ _; inv_tac)
    | (guard_inv_head cleanupWait; refine Inv.cleanupWait ?_ _; inv_tac)
    | (guard_inv_head syncFamily; refine Inv.syncFamily ?_ _; inv_tac))

/-! ## Programs that keep the invariant -/

theorem Pres.pure {α : Type} (x : α) : Pres (pure x : EM α) := by unfold Pres; exact fun _ h => h

theorem Pres.bind {α β : Type} {m : EM α} {f : α → EM β} (hm : Pres m) (hf : ∀ x, Pres (f x)) :
    Pres (m >>= f) := by
  unfold Pres at *; exact fun s h => hf _ _ (hm s h)

theorem Pres.getE_bind {β : Type} {f : Engine → EM β} (hf : ∀ e, Inv e → Pres (f e)) :
    Pres (getE >>= f) := by
  unfold Pres at *; exact fun s h => hf s.1 h s h

theorem Pres.getE : Pres getE := by unfold Pres; exact fun _ h => h

theorem Pres.setE {e : Engine} (h : Inv e) : Pres (setE e) := by unfold Pres; exact fun _ _ => h

theorem Pres.emit (cs : List Cmd) : Pres (emit cs) := by unfold Pres; exact fun _ h => h

theorem Pres.forIn {α β : Type} (xs : List α) (b : β) {f : α → β → EM (ForInStep β)}
    (hf : ∀ x b, Pres (f x b)) : Pres (forIn xs b f) := by
  induction xs generalizing b with
  | nil => exact Pres.pure b
  | cons x xs ih =>
    simp only [List.forIn_cons]
    refine Pres.bind (hf x b) fun r => ?_
    cases r with
    | done b' => exact Pres.pure b'
    | yield b' => exact ih b'

theorem Pres.let_ {α β : Type} {v : α} {f : α → EM β} (h : Pres (f v)) :
    Pres (let x := v; f x) := h

open Lean Elab Tactic Meta in
/-- One step on a goal `Pres m`, chosen by the head of `m` (never by
unification, which could unfold the engine's functions). -/
elab "pres_step" : tactic => do
  let t ← instantiateMVars (← getMainTarget)
  if t.isForall then evalTactic (← `(tactic| intro _)); return
  let some m := (match t.getAppFnArgs with
    | (``Pres, #[_, m]) => some m
    | _ => none) | throwError "not Pres"
  let m := m.consumeMData.headBeta
  if m.isLet then evalTactic (← `(tactic| apply Pres.let_)); return
  let fn := m.getAppFn.consumeMData
  if let .const n _ := fn then
    if n == ``Bind.bind then
      let args := m.getAppArgs
      if args.size == 6 && args[4]!.isConstOf ``getE then
        evalTactic (← `(tactic| (apply Pres.getE_bind; intro _ _)))
      else evalTactic (← `(tactic| apply Pres.bind))
      return
    if n == ``Pure.pure then evalTactic (← `(tactic| exact Pres.pure _)); return
    if n == ``emit then evalTactic (← `(tactic| exact Pres.emit _)); return
    if n == ``getE then evalTactic (← `(tactic| exact Pres.getE)); return
    if n == ``setE then evalTactic (← `(tactic| (apply Pres.setE; inv_tac))); return
    if n == ``ForIn.forIn then evalTactic (← `(tactic| apply Pres.forIn)); return
    if n == ``ite || n == ``dite || (← isMatcher n) then evalTactic (← `(tactic| split)); return
  if fn.isFVar then
    -- a join point or local function: inline it
    evalTactic (← `(tactic| (dsimp only; skip))); return
  throwError "pres_step: unknown program head"

/-- Walks a `do` block: binds, reads, writes, loops and branches. `lemmas`
close calls to other programs. -/
syntax "pres" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| pres) => `(tactic| pres [])
  | `(tactic| pres [$ls,*]) => `(tactic| repeat' (first
    | pres_step
    $[| (apply $ls)]*))

/-! ## Helpers that never touch runs -/

theorem Pres.writeEntity (ai : Nat) : Pres (writeEntity ai) := by
  unfold HALean.Automation.writeEntity; pres

theorem Pres.setupWait (r : Run) (t : Template.Tmpl) : Pres (setupWait r t) := by
  unfold HALean.Automation.setupWait; pres

theorem Pres.updateTimeEntity (o : Owner) (idx : Nat) (eid : String) (off : Int)
    (new : Option EntityState) : Pres (updateTimeEntity o idx eid off new) := by
  unfold HALean.Automation.updateTimeEntity; pres

theorem Pres.attachTriggers (o : Owner) (trigs : List Trigger) : Pres (attachTriggers o trigs) := by
  unfold HALean.Automation.attachTriggers; pres [Pres.updateTimeEntity]

/-! ## The run handlers -/

theorem HPres.out : HPres Handlers.out := by
  constructor <;> intros <;> simp only [Handlers.out] <;> pres

attribute [local irreducible] HALean.Automation.exec

section
variable {h : Handlers} (hh : HPres h)
include hh

theorem Pres.finishRunH (r : Run) (x : RunEnd) : Pres (finishRunH h r x) := by
  unfold HALean.Automation.finishRunH
  pres [hh.finishBranch, hh.answer, hh.releaseQueue, Pres.writeEntity]

theorem Pres.releaseQueueH (ai : Nat) : Pres (releaseQueueH h ai) := by
  unfold HALean.Automation.releaseQueueH; pres [hh.drive]

theorem Pres.finishBranchH (p k : Nat) (x : RunEnd) : Pres (finishBranchH h p k x) := by
  unfold HALean.Automation.finishBranchH; pres [hh.finishRun]

theorem Pres.answerH (c : Caller) (x : CallRes) : Pres (answerH h c x) := by
  unfold HALean.Automation.answerH; pres [hh.finishRun, hh.cancelRun]

theorem Pres.continueNowH (c : Caller) : Pres (continueNowH h c) := by
  unfold HALean.Automation.continueNowH; pres [hh.drive]

theorem Pres.stopRunH (id : Nat) (b : Bool) : Pres (stopRunH h id b) := by
  unfold HALean.Automation.stopRunH
  pres [hh.stopRun, hh.answer, hh.releaseQueue, Pres.writeEntity]

theorem Pres.cancelRunH (id : Nat) : Pres (cancelRunH h id) := by
  unfold HALean.Automation.cancelRunH
  pres [hh.finishBranch, hh.answer, hh.releaseQueue, Pres.writeEntity]

theorem Pres.callLocalH (c : Caller) (ops : List HALean.Script.LocalOp) : Pres (callLocalH h c ops) := by
  unfold HALean.Automation.callLocalH
  pres [hh.stopRun, hh.answer, hh.startScript, hh.continueNow, Pres.writeEntity]

omit hh in
/-- Without script entities, `startScript` has nothing to start. -/
theorem Pres.startScriptH (ai : Nat) (vs : List (String × Template.Value)) (c : Option Caller)
    (st : List Nat) : Pres (startScriptH h ai vs c st) := by
  unfold HALean.Automation.startScriptH
  apply Pres.getE_bind
  intro e he
  split
  · rename_i heq
    simp only [he.1, List.getElem?_nil, Prod.mk.injEq, reduceCtorEq, and_false] at heq
  · exact Pres.pure _

theorem Pres.driveH (r : Run) : Pres (driveH h r) := by
  unfold HALean.Automation.driveH
  apply Pres.getE_bind
  intro e he
  generalize exec { env := e.condEnv, nextCallId := e.nextCallId } r = out
  obtain ⟨res, cmds, ctx⟩ := out
  cases res with
  | spawn r' branches coe =>
    dsimp only
    refine Pres.bind (Pres.setE ((Inv.mk he).syncFamily _)) fun _ => ?_
    refine Pres.bind (Pres.emit _) fun _ => ?_
    apply Pres.getE_bind
    intro e1 he1
    apply Pres.setE
    refine Inv.mkBranches (he1.replaceRun _) ?_
    intro k hk
    simp only [List.mem_map] at hk
    obtain ⟨_, _, rfl⟩ := hk
    simp
  | blocked r' =>
    dsimp only
    pres [hh.callLocal, Pres.setupWait, Pres.attachTriggers]
  | done r' x =>
    dsimp only
    refine Pres.bind (Pres.setE ((Inv.mk he).syncFamily _)) fun _ => ?_
    refine Pres.bind (Pres.emit _) fun _ => ?_
    exact hh.finishRun _ _

end

theorem HPres.next {h : Handlers} (hh : HPres h) : HPres h.next where
  drive := Pres.driveH hh
  finishRun := Pres.finishRunH hh
  releaseQueue := Pres.releaseQueueH hh
  finishBranch := Pres.finishBranchH hh
  answer := Pres.answerH hh
  continueNow := Pres.continueNowH hh
  stopRun := Pres.stopRunH hh
  cancelRun := Pres.cancelRunH hh
  startScript := Pres.startScriptH
  callLocal := Pres.callLocalH hh

theorem HPres.handlers : ∀ n, HPres (handlers n)
  | 0 => HPres.out
  | n + 1 => (HPres.handlers n).next

theorem HPres.engine : HPres engine := HPres.handlers _

theorem Pres.drive (r : Run) : Pres (drive r) := HPres.engine.drive r
theorem Pres.finishRun (r : Run) (x : RunEnd) : Pres (finishRun r x) := HPres.engine.finishRun r x

/-! ## Admission -/

theorem Admit.eq_restart {x : Admit} (h : (x == Admit.restart) = true) : x = .restart := by
  cases x <;> first | rfl | exact (Bool.false_ne_true h).elim

theorem Admit.ne_restart {x : Admit} (h : ¬(x == Admit.restart) = true) : x ≠ .restart :=
  fun hx => by subst hx; exact h rfl

/-- `admit` lets a run start (or queue) only below the bound. -/
theorem admit_room {a : Automation} {n : Nat} (hmax : 1 ≤ a.maxRuns) (hn : n ≤ cap a)
    (hd : ∀ why, admit a.mode a.maxRuns n = .reject why → False)
    (hnr : ¬(admit a.mode a.maxRuns n == .restart) = true) : n + 1 ≤ cap a := by
  have hnr' := Admit.ne_restart hnr
  unfold cap at hn ⊢
  unfold admit at hd hnr'
  by_cases h0 : n = 0
  · subst h0; cases a.mode <;> simp <;> omega
  · cases hm : a.mode <;> simp [hm, h0] at hd hnr' hn ⊢
    · by_cases hx : n = a.maxRuns
      · exact (hd "Maximum number of runs exceeded" (by simp [hx])).elim
      · omega
    · by_cases hx : n = a.maxRuns
      · exact (hd "Maximum number of runs exceeded" (by simp [hx])).elim
      · omega

theorem runsOf_append_run (e e' : Engine) (run : Run) (hr : e'.runs = e.runs ++ [run])
    (hrp : run.parent = none) (ai : Nat) :
    runsOf e' ai = if run.autoIdx = ai then runsOf e ai ++ [run] else runsOf e ai := by
  have := runsOf_append_top e run ai hrp
  simp only [runsOf] at this ⊢
  rw [hr]; exact this

/-- Admission without `restart`: one more run, within the bound. -/
theorem Inv.admitted {e : Engine} {ai : Nat} {a : Automation} (h : Inv e)
    (ha : e.automations[ai]? = some a)
    (hd : ∀ why, admit a.mode a.maxRuns (runsOf e ai).length = .reject why → False)
    (hnr : ¬(admit a.mode a.maxRuns (runsOf e ai).length == .restart) = true)
    (run : Run) {e' : Engine} (hr : e'.runs = e.runs ++ [run]) (hrai : run.autoIdx = ai)
    (hrp : run.parent = none) (ha' : e'.automations = e.automations) (hs' : e'.scripts = e.scripts) :
    Inv e' := by
  refine ⟨hs'.trans h.1, fun ai' a' hai' => ?_⟩
  rw [ha'] at hai'
  obtain ⟨h1, h2⟩ := h.2 ai' a' hai'
  refine ⟨h1, ?_⟩
  rw [runsOf_append_run e e' run hr hrp]
  by_cases hx : run.autoIdx = ai'
  · subst hrai
    simp only [hx, ↓reduceIte]
    subst hx
    rw [ha] at hai'; cases hai'
    simp only [List.length_append, List.length_singleton]
    exact admit_room h1 h2 hd hnr
  · simp only [hx, ↓reduceIte]; exact h2

theorem Pres.stopRun (id : Nat) (b : Bool) : Pres (stopRun id b) := HPres.engine.stopRun id b

/-- `restart` stops the other runs first, then admits the new run again
(`start`, as none is left). -/
theorem Pres.restartRun (ai : Nat) (tv : TriggerVars) (vs : List (String × Template.Value))
    (existing : List Run) : Pres (restartRun ai tv vs existing) := by
  unfold HALean.Automation.restartRun
  pres [Pres.stopRun]
  all_goals
    apply Pres.setE
    apply Inv.admitted <;> first
      | assumption
      | rfl
      | (intro why hw; simp_all)
      | (simp_all; decide)

/-- `queued` and `parallel` admit below `max`. -/
theorem Pres.triggerAutomation (ai : Nat) (tv : TriggerVars) : Pres (triggerAutomation ai tv) := by
  unfold HALean.Automation.triggerAutomation
  pres [Pres.drive, Pres.restartRun]
  all_goals
    apply Pres.setE
    apply Inv.admitted <;> first
      | assumption
      | rfl
      | (intro why hw; simp_all)
      | (simp_all; decide)

/-! ## Triggers, timers and inputs -/

theorem Pres.fire (o : Owner) (tv : TriggerVars) : Pres (fire o tv) := by
  unfold HALean.Automation.fire; pres [Pres.triggerAutomation]

theorem Pres.resumeWokenF : ∀ n, Pres (resumeWokenF n)
  | 0 => by unfold HALean.Automation.resumeWokenF; pres
  | n + 1 => by unfold HALean.Automation.resumeWokenF; pres [Pres.drive, Pres.resumeWokenF n, Pres.writeEntity]

theorem Pres.resumeWoken : Pres resumeWoken := Pres.resumeWokenF _

theorem Pres.addPeriodPending (o : Owner) (key : Owner × Nat × String) (us : Int) (check : SameCheck)
    (tv : TriggerVars) : Pres (addPeriodPending o key us check tv) := by
  unfold HALean.Automation.addPeriodPending; pres

theorem Pres.logPeriodError (o : Owner) (msg : String) : Pres (logPeriodError o msg) := by
  unfold HALean.Automation.logPeriodError; pres

theorem Pres.onStateTrigger (o : Owner) (t : Trigger) (eid : String) (old new : Option EntityState) :
    Pres (onStateTrigger o t eid old new) := by
  unfold HALean.Automation.onStateTrigger
  pres [Pres.fire, Pres.addPeriodPending, Pres.logPeriodError]

theorem Pres.onNumericTrigger (o : Owner) (t : Trigger) (eid : String) (old new : Option EntityState) :
    Pres (onNumericTrigger o t eid old new) := by
  unfold HALean.Automation.onNumericTrigger
  pres [Pres.fire, Pres.addPeriodPending, Pres.logPeriodError]

theorem Pres.getTT (o : Owner) (idx : Nat) : Pres (getTT o idx) := by
  unfold HALean.Automation.getTT; pres

theorem Pres.saveTT (st : TmplTrig) : Pres (saveTT st) := by
  unfold HALean.Automation.saveTT; pres

theorem Pres.templateListener (o : Owner) (t : Trigger) (forP : Option ForPeriod) (st : TmplTrig)
    (r : Except String Template.Value) (ev : Option Deferred) :
    Pres (templateListener o t forP st r ev) := by
  unfold HALean.Automation.templateListener
  pres [Pres.fire, Pres.saveTT, Pres.logPeriodError]

theorem Pres.templateRefresh (o : Owner) (t : Trigger) (ev : Option Deferred) :
    Pres (templateRefresh o t ev) := by
  unfold HALean.Automation.templateRefresh
  pres [Pres.getTT, Pres.saveTT, Pres.templateListener]

theorem Pres.trackerGate (st : TmplTrig) (eid : String) (old new : Option EntityState) (replay : Bool) :
    Pres (trackerGate st eid old new replay) := by
  unfold HALean.Automation.trackerGate; pres [Pres.saveTT]

theorem Pres.waitRefresh (st : TmplTrig) : Pres (waitRefresh st) := by
  unfold HALean.Automation.waitRefresh; pres [Pres.saveTT]

theorem Pres.resumeRuns (rids : List Nat) : Pres (resumeRuns rids) := by
  unfold HALean.Automation.resumeRuns; pres [Pres.drive]

theorem Pres.onWaitTrackers (eid : String) (old new : Option EntityState) :
    Pres (onWaitTrackers eid old new) := by
  unfold HALean.Automation.onWaitTrackers; pres [Pres.trackerGate, Pres.waitRefresh]

theorem Pres.onTemplateTrigger (o : Owner) (t : Trigger) (eid : String) (old new : Option EntityState)
    (replay : Bool) : Pres (onTemplateTrigger o t eid old new replay) := by
  unfold HALean.Automation.onTemplateTrigger
  pres [Pres.getTT, Pres.trackerGate, Pres.templateRefresh]

theorem Pres.onZoneTrigger (o : Owner) (t : Trigger) (eid : String) (old new : Option EntityState) :
    Pres (onZoneTrigger o t eid old new) := by
  unfold HALean.Automation.onZoneTrigger; pres [Pres.fire]

theorem Pres.onStateChanged (eid : String) (old new : Option EntityState) :
    Pres (onStateChanged eid old new) := by
  unfold HALean.Automation.onStateChanged
  pres [Pres.onStateTrigger, Pres.onNumericTrigger, Pres.onTemplateTrigger, Pres.onZoneTrigger,
    Pres.updateTimeEntity, Pres.onWaitTrackers, Pres.resumeRuns, Pres.resumeWoken]

theorem Pres.onEvent (ty : String) (data : Json) : Pres (onEvent ty data) := by
  unfold HALean.Automation.onEvent; pres [Pres.fire]

theorem Pres.onMqtt (topic payload : String) (qos : Nat) (retain : Bool) :
    Pres (onMqtt topic payload qos retain) := by
  unfold HALean.Automation.onMqtt; pres [Pres.fire]

theorem Pres.onWebhook (r : WebhookRequest) : Pres (onWebhook r) := by
  unfold HALean.Automation.onWebhook; pres [Pres.fire]

theorem Pres.fireTimeTriggers (sec : Nat) (tz : Int) : Pres (fireTimeTriggers sec tz) := by
  unfold HALean.Automation.fireTimeTriggers
  pres [Pres.fire, Pres.getTT, Pres.templateRefresh, Pres.waitRefresh, Pres.resumeRuns, Pres.resumeWoken]

theorem Pres.fireDueF (t : Millis) : ∀ n, Pres (fireDueF t n)
  | 0 => by unfold HALean.Automation.fireDueF; pres
  | n + 1 => by
    unfold HALean.Automation.fireDueF
    pres [Pres.fire, Pres.resumeWoken, Pres.drive, Pres.finishRun, Pres.saveTT, Pres.trackerGate,
      Pres.waitRefresh, Pres.resumeRuns, Pres.onTemplateTrigger, Pres.fireDueF t n]

theorem Pres.fireDue (t : Millis) : Pres (fireDue t) := Pres.fireDueF t _

theorem Pres.fireSunF (t : Millis) : ∀ n, Pres (fireSunF t n)
  | 0 => by unfold HALean.Automation.fireSunF; pres
  | n + 1 => by
    unfold HALean.Automation.fireSunF; pres [Pres.fire, Pres.resumeWoken, Pres.fireSunF t n]

theorem Pres.fireSun (t : Millis) : Pres (fireSun t) := Pres.fireSunF t _

theorem Pres.fireTimePointsF (t : Millis) : ∀ n, Pres (fireTimePointsF t n)
  | 0 => by unfold HALean.Automation.fireTimePointsF; pres
  | n + 1 => by
    unfold HALean.Automation.fireTimePointsF; pres [Pres.fire, Pres.resumeWoken, Pres.fireTimePointsF t n]

theorem Pres.fireTimePoints (t : Millis) : Pres (fireTimePoints t) := Pres.fireTimePointsF t _

theorem Pres.advanceTo (now : Instant) : Pres (advanceTo now) := by
  unfold HALean.Automation.advanceTo
  pres [Pres.fireDue, Pres.fireSun, Pres.fireTimePoints, Pres.fireTimeTriggers]

theorem Pres.initArmed : Pres initArmed := by
  unfold HALean.Automation.initArmed; pres [Pres.attachTriggers]

/-- The engine `init` builds: no runs, no scripts. -/
theorem Inv.init (autos : List Automation) (sts : List EntityState) (now : Instant)
    (loc : Option Sun.Observer) (h : ∀ a ∈ autos, 1 ≤ a.maxRuns) :
    Inv { automations := autos, states := sts.map (fun s => (s.entityId, s)), now,
          lastSec := now.utc / 1000, location := loc } := by
  refine ⟨rfl, fun ai a ha => ⟨h a (List.mem_of_getElem? ha), ?_⟩⟩
  simp [runsOf]

theorem Pres.handle (i : Input) (hi : i.ok) : Pres (handle i) := by
  cases i with
  | init autos sts now loc =>
    dsimp only [HALean.Automation.handle]
    exact Pres.bind (Pres.setE (Inv.init autos sts now loc hi)) fun _ => Pres.initArmed
  | stateChanged =>
    dsimp only [HALean.Automation.handle]; pres [Pres.advanceTo, Pres.onStateChanged, Pres.fireDue]
  | event =>
    dsimp only [HALean.Automation.handle]; pres [Pres.advanceTo, Pres.onEvent, Pres.resumeWoken]
  | tick => dsimp only [HALean.Automation.handle]; exact Pres.advanceTo _
  | mqtt =>
    dsimp only [HALean.Automation.handle]; pres [Pres.advanceTo, Pres.onMqtt, Pres.resumeWoken]
  | webhook =>
    dsimp only [HALean.Automation.handle]; pres [Pres.advanceTo, Pres.onWebhook, Pres.resumeWoken]
  | serviceResult =>
    dsimp only [HALean.Automation.handle]
    pres [Pres.advanceTo, Pres.drive, Pres.finishRun, Pres.resumeWoken]

/-- **One input keeps the bound.** An engine without script entities whose
automations are within their bound stays so after any input (an `init`
needs `max ≥ 1`). -/
theorem Inv.step {e : Engine} (he : Inv e) (i : Input) (hi : i.ok) : Inv (e.step i).1 := by
  have := Pres.handle i hi
  unfold Pres at this
  exact this (e, []) he

/-- The empty engine has nothing to bound. -/
theorem Inv.empty : Inv ({} : Engine) := ⟨rfl, fun ai a ha => by simp at ha⟩

/-- Any sequence of inputs keeps the bound. -/
theorem Inv.steps {e : Engine} (he : Inv e) (is : List Input) (hi : ∀ i ∈ is, i.ok) :
    Inv (is.foldl (fun e i => (e.step i).1) e) := by
  induction is generalizing e with
  | nil => exact he
  | cons i is ih =>
    exact ih (he.step i (hi i List.mem_cons_self)) fun j hj => hi j (List.mem_cons_of_mem _ hj)

/-- **The engine-wide bound.** Start the engine with `init` (automations with
`max ≥ 1`, no script entities), then feed it any inputs (every later `init`
also with `max ≥ 1`). Afterwards a `single` or `restart` automation has at
most one live run, and a `queued` or `parallel` one at most `max`. -/
theorem runs_bounded (autos : List Automation) (sts : List EntityState) (now : Instant)
    (loc : Option Sun.Observer) (hmax : ∀ a ∈ autos, 1 ≤ a.maxRuns)
    (is : List Input) (hi : ∀ i ∈ is, i.ok) (ai : Nat) (a : Automation) :
    let e := is.foldl (fun e i => (e.step i).1) (Engine.step {} (.init autos sts now loc)).1
    e.automations[ai]? = some a →
      ((a.mode = .single ∨ a.mode = .restart) → (runsOf e ai).length ≤ 1) ∧
      ((a.mode = .queued ∨ a.mode = .parallel) → (runsOf e ai).length ≤ a.maxRuns) := by
  intro e ha
  have h := ((Inv.empty.step (.init autos sts now loc) hmax).steps is hi).2 ai a ha
  refine ⟨fun hm => ?_, fun hm => ?_⟩ <;> have h2 := h.2 <;> unfold cap at h2 <;>
    rcases hm with hm | hm <;> rw [hm] at h2 <;> exact h2


/-! ### `halean-automation`'s input path: the decoder gives `max ≥ 2` -/

theorem maxRunsOf_ge (v : Json) (n : Nat) (h : maxRunsOf v = .ok n) : 2 ≤ n := by
  unfold maxRunsOf at h
  cases hp : pyIntOfJson? v with
  | none => simp [hp] at h
  | some i =>
    simp only [hp] at h
    split at h
    · simp at h
    · simp at h; omega

theorem bind_ok_inv {α β : Type} (x : Except String α) (f : α → Except String β) (b : β)
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [bind, Except.bind]

/-- What `decodeAutomation` accepts: a mapping that is no blueprint automation, whose `mode` is
read by `modeOf` and whose `max` by `maxRunsOf` (10 when absent). -/
theorem decodeAutomation_inv (j : Json) (n : Nat) (eid : Option String) (x : Automation)
    (h : decodeAutomation j n eid = .ok x) :
    (∃ kvs, j = .obj kvs) ∧ has j "use_blueprint" = false ∧ modeOf j = .ok x.mode ∧
    ((field? j "max" = none ∧ x.maxRuns = 10) ∨
      ∃ v, field? j "max" = some v ∧ maxRunsOf v = .ok x.maxRuns) := by
  delta decodeAutomation at h
  dsimp only at h
  split at h
  · rename_i kvs
    split at h
    · cases h
    · rename_i hbp
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨md, hmd, h⟩ := bind_ok_inv _ _ _ h
      refine ⟨⟨kvs, rfl⟩, by simpa using hbp, ?_⟩
      split at h
      · rename_i hf
        simp only [bind, pure, Except.bind, Except.pure, Except.ok.injEq] at h
        subst h
        exact ⟨hmd, .inl ⟨hf, rfl⟩⟩
      · rename_i v hf
        split at h
        · rename_i m hm
          simp only [bind, pure, Except.bind, Except.pure, Except.ok.injEq] at h
          subst h
          exact ⟨hmd, .inr ⟨v, hf, hm⟩⟩
        · simp [bind, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, Except.bind] at h
  · cases h

/-- A decoded automation has `max ≥ 2` (HA's `Coerce(int), Range(min=2)`, or the default 10). -/
theorem decodeAutomation_max (j : Json) (n : Nat) (eid : Option String) (x : Automation)
    (h : decodeAutomation j n eid = .ok x) : 2 ≤ x.maxRuns := by
  rcases (decodeAutomation_inv j n eid x h).2.2.2 with ⟨-, h10⟩ | ⟨v, -, hv⟩
  · omega
  · exact maxRunsOf_ge _ _ hv

/-- `max` is accepted exactly as a whole number of at least 2 (`Coerce(int), Range(min=2)`). -/
theorem maxRunsOf_ok_iff (v : Json) (n : Nat) :
    maxRunsOf v = .ok n ↔ ∃ i : Int, pyIntOfJson? v = some i ∧ 2 ≤ i ∧ n = i.toNat := by
  unfold maxRunsOf
  cases hp : pyIntOfJson? v with
  | none => simp
  | some i =>
    by_cases hi : i < 2
    · simp [hi]; intro _; omega
    · simp [hi]; constructor
      · rintro rfl; exact ⟨by omega, rfl⟩
      · rintro ⟨_, rfl⟩; rfl

/-- A decoded automation's limit is its configured `max`, or 10 when none is given. -/
theorem decodeAutomation_maxRuns (j : Json) (n : Nat) (eid : Option String) (x : Automation)
    (h : decodeAutomation j n eid = .ok x) :
    (field? j "max" = none → x.maxRuns = 10) ∧
    (∀ v, field? j "max" = some v →
      ∃ i : Int, pyIntOfJson? v = some i ∧ 2 ≤ i ∧ x.maxRuns = i.toNat) := by
  rcases (decodeAutomation_inv j n eid x h).2.2.2 with ⟨hf, h10⟩ | ⟨v, hf, hv⟩
  · exact ⟨fun _ => h10, fun v hv => by rw [hf] at hv; cases hv⟩
  · refine ⟨fun h0 => (by rw [hf] at h0; cases h0), fun v' hv' => ?_⟩
    rw [hf] at hv'
    cases hv'
    exact (maxRunsOf_ok_iff _ _).mp hv

/-- `modeOf` reads the four mode texts, `single` when the key is absent, and refuses any
other value (`HALeanSpec.ModeOf`). -/
theorem modeOf_ok_iff (j : Json) (m : Mode) :
    modeOf j = .ok m ↔ HALeanSpec.ModeOf (field? j "mode") = some m := by
  unfold modeOf HALeanSpec.ModeOf
  split <;> simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] <;> simp_all

/-- A decoded automation has the mode its `mode` value names: `single` when the key is absent,
one of the four texts otherwise (any other value is refused). -/
theorem decodeAutomation_mode (j : Json) (n : Nat) (eid : Option String) (x : Automation)
    (h : decodeAutomation j n eid = .ok x) :
    HALeanSpec.ModeOf (field? j "mode") = some x.mode :=
  (modeOf_ok_iff j x.mode).mp (decodeAutomation_inv j n eid x h).2.2.1

/-- An item that is not a mapping, and a blueprint automation, are refused. -/
theorem decodeAutomation_refuses (j : Json) (n : Nat) (eid : Option String)
    (h : (∀ kvs, j ≠ .obj kvs) ∨ has j "use_blueprint" = true) :
    ∃ m, decodeAutomation j n eid = .error m := by
  cases hd : decodeAutomation j n eid with
  | error m => exact ⟨m, rfl⟩
  | ok x =>
    obtain ⟨⟨kvs, hk⟩, hb, -⟩ := decodeAutomation_inv j n eid x hd
    rcases h with h | h
    · exact absurd hk (h kvs)
    · rw [hb] at h; cases h

theorem init_loop (eids : List (Option String)) (l : List (Json × Nat))
    (b : List Automation × List Rejected) (hb : ∀ a ∈ b.1, 2 ≤ a.maxRuns)
    (s : List Automation × List Rejected)
    (h : (forIn l b fun (x : Json × Nat) (__s : List Automation × List Rejected) =>
        (match decodeAutomation x.fst x.snd (eids.getD x.snd none) with
          | Except.ok x => pure (ForInStep.yield (__s.fst ++ [x], __s.snd))
          | Except.error why => pure (ForInStep.yield (__s.fst, __s.snd ++ [{ id := (str? x.fst "id").getD "?", reason := why, index := some x.snd }])) :
          Except String (ForInStep (List Automation × List Rejected)))) = .ok s) :
    ∀ a ∈ s.1, 2 ≤ a.maxRuns := by
  induction l generalizing b with
  | nil =>
    have : b = s := by simpa [pure, Except.pure] using h
    subst this; exact hb
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    cases hd : decodeAutomation x.fst x.snd (eids.getD x.snd none) with
    | ok y =>
      simp only [hd, pure, Except.pure, bind, Except.bind] at h
      refine ih _ ?_ h
      intro a ha
      simp at ha
      rcases ha with ha | rfl
      · exact hb a ha
      · exact decodeAutomation_max _ _ _ _ hd
    | error why =>
      simp only [hd, pure, Except.pure, bind, Except.bind] at h
      refine ih _ ?_ h
      exact hb

theorem decodeInput_ok (j : Json) (i : Input) (r : List Rejected)
    (h : decodeInput j = .ok (i, r)) : i.ok := by
  delta decodeInput at h
  dsimp only at h
  cases i with
  | init autos sts now loc =>
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨s, hs, h⟩ := bind_ok_inv _ _ _ h
        have := init_loop _ _ ([], []) (by simp) s hs
        simp [pure, Except.pure] at h
        have h1 := h.1.1
        subst h1
        intro a ha
        exact Nat.le_trans (by decide) (this a ha)
      all_goals
        simp_all [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw]
        repeat' (first | done | (split at h <;> try simp_all [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw]))
    · simp [throw, throwThe, MonadExcept.throw] at h
  | _ => trivial

/-- Every input the line decoder produces is `ok`: an `init` has `max ≥ 1` everywhere. -/
theorem processLine_inv {e : Engine} (he : Inv e) (line : String) : Inv (processLine e line).1 := by
  unfold processLine
  cases hd : (Json.parse line >>= decodeInput) with
  | error err => exact he
  | ok p =>
    obtain ⟨i, rej⟩ := p
    have hi : i.ok := by
      cases hp : Json.parse line with
      | error err => simp [hp, bind, Except.bind] at hd
      | ok j => simp [hp, bind, Except.bind] at hd; exact decodeInput_ok j i rej hd
    exact he.step i hi

theorem processLine_steps {e : Engine} (he : Inv e) (lines : List String) :
    Inv (lines.foldl (fun e l => (processLine e l).1) e) := by
  induction lines generalizing e with
  | nil => exact he
  | cons l ls ih => exact ih (processLine_inv he l)

/-- **The engine-wide bound from `halean-automation`'s input path.** Feed the engine, from its
initial state, any lines the way `processLine` reads them: the decoder gives every automation a
`max` of at least 2, so no hypothesis on `max` is needed. -/
theorem runs_bounded_lines (lines : List String) (ai : Nat) (a : Automation) :
    let e := lines.foldl (fun e l => (processLine e l).1) (default : Engine)
    e.automations[ai]? = some a →
      ((a.mode = .single ∨ a.mode = .restart) → (runsOf e ai).length ≤ 1) ∧
      ((a.mode = .queued ∨ a.mode = .parallel) → (runsOf e ai).length ≤ a.maxRuns) := by
  intro e ha
  have h := ((processLine_steps (Inv.empty : Inv (default : Engine)) lines).2 ai a ha)
  refine ⟨fun hm => ?_, fun hm => ?_⟩ <;> have h2 := h.2 <;> unfold cap at h2 <;>
    rcases hm with hm | hm <;> rw [hm] at h2 <;> exact h2

end HALean.Automation
