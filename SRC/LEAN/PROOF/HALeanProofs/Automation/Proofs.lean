/-
  First theorems about the translated engine.
-/
import CODE.HALean.Automation.Engine
import PROOF.HALeanProofs.Template.Proofs
import PROOF.HALeanProofs.Automation.EngineSpec3
import PROOF.HALeanProofs.Automation.ConfigSpec
import SPEC.HALeanSpec.Definitions.Engine
open Lean

namespace HALean.Automation

/-! ### Conditions -/

/-- An empty `and` is true (`AndConditionChecker` with no conditions). -/
theorem evalAnd_nil (env : CondEnv) : evalCond env (.and []) = .ok (some true) := by
  simp [evalCond, evalAnd]

/-- An empty `or` is false. -/
theorem evalOr_nil (env : CondEnv) : evalCond env (.or []) = .ok (some false) := by
  simp [evalCond, evalOr]

/-- A disabled condition returns `None` … -/
theorem evalCond_disabled (env : CondEnv) : evalCond env .disabled = .ok none := by
  simp [evalCond]

/-- … which `not` treats as falsy, so `not [disabled]` is true. -/
theorem evalNot_disabled (env : CondEnv) :
    evalCond env (.not [.disabled]) = .ok (some true) := by
  simp [evalCond, evalNot]

/-- … and `and` skips, so disabling every condition of an `and` makes it true. -/
theorem evalAnd_all_disabled (env : CondEnv) (n : Nat) :
    evalAnd env (List.replicate n .disabled) [] = .ok (some true) := by
  induction n with
  | zero => simp [evalAnd]
  | succ n ih => simp [List.replicate_succ, evalAnd, evalCond, ih]

/-- An automation with no conditions always passes its condition check. -/
theorem checkAutomationConditions_nil (env : CondEnv) :
    checkAutomationConditions env [] = true := by
  simp [checkAutomationConditions, evalAnd]

/-- `_test_conditions` on an empty list is `True`. -/
theorem testConditions_nil (env : CondEnv) : testConditions env [] = some true := rfl

/-! ### State matching (`process_state_match`) -/

/-- `not_to: X` matches exactly what `to: X` does not. -/
theorem match_invert (vs : List Json) (v : Json) :
    StateMatch.matches { values := some vs, invert := true } v
      = !StateMatch.matches { values := some vs, invert := false } v := by
  simp [StateMatch.matches]

/-- With neither from/to given, every value matches. -/
theorem match_all (v : Json) : StateMatch.matches {} v = true := by
  simp [StateMatch.matches]

/-! ### Run modes (`Script.async_run`) -/

/-- `single`: a second run is admitted only when nothing is running. -/
theorem single_exclusive (m n : Nat) :
    (admit .single m n = .start) ↔ n = 0 := by
  unfold admit; by_cases h : n = 0 <;> simp [h]

/-- `restart` never rejects a trigger. -/
theorem restart_never_rejects (m n : Nat) (why : String) :
    admit .restart m n ≠ .reject why := by
  unfold admit; by_cases h : n = 0 <;> simp [h]

/-- `queued`/`parallel`: admitting never takes the number of runs above `max`
(given the invariant `n ≤ max` and `max ≥ 1`, which config validation ensures). -/
theorem admit_bounded (mode : Mode) (m n : Nat) (hm : 1 ≤ m) (hn : n ≤ m)
    (hmode : mode ≠ .restart) (hadm : admit mode m n = .start ∨ admit mode m n = .enqueue) :
    n + 1 ≤ m := by
  unfold admit at hadm
  by_cases h0 : n = 0
  · omega
  · by_cases hs : mode = .single
    · subst hs; simp [h0] at hadm
    · by_cases hmax : n = m
      · subst hmax; simp [h0, hs, hmode] at hadm
      · omega

/-- A `queued` script with work in flight always queues (never runs in parallel). -/
theorem queued_waits (m n : Nat) (h0 : n ≠ 0) (hm : n ≠ m) :
    admit .queued m n = .enqueue := by
  unfold admit; simp [h0, hm]

end HALean.Automation

/-! ### Template conditions -/

namespace HALean.Automation

/-- A template condition whose template is static (e.g. `value_template: "true"`)
is decided by its text alone, case-insensitively, as `condition.async_template`
does. -/
theorem templateCond_static (env : CondEnv) (t : Template.Tmpl) (h : t.isStatic = true) :
    templateCond env t = .ok (t.src.toLower == "true") := by
  simp [templateCond, Template.render_static t _ h]

end HALean.Automation

/-! ### Review 2: the specs' bridges to `evalCond`, `triggerAutomation`, `step` and `onStateTrigger` -/

namespace HALean.Automation

theorem evalNot_skip_none (env : CondEnv) (c : Condition) (post : List Condition)
    (h : evalCond env c = .ok none) :
    ∀ (pre : List Condition) (errs : List String),
      evalNot env (pre ++ c :: post) errs = evalNot env (pre ++ post) errs := by
  intro pre
  induction pre with
  | nil => intro errs; simp [evalNot, h]
  | cons p ps ih =>
    intro errs
    simp only [List.cons_append, evalNot]
    split <;> first | rfl | exact ih _

theorem condition_dispatch (env : CondEnv) (cs : List Condition) :
    evalCond env (.and cs) = evalAnd env cs [] ∧
    evalCond env (.or cs) = evalOr env cs [] ∧
    evalCond env (.not cs) = evalNot env cs [] := ⟨rfl, rfl, rfl⟩

theorem step_if_exact (ctx : ExecCtx) (r : Run) (cs : List Condition) (th : List Action)
      (el : Option (List Action)) (as : List Action) (c : Bool) (rest : List Frame)
      (h : r.frames = .seq (.ifThen cs th el :: as) c :: rest) :
      step ctx r =
        (.next { r with frames :=
          if testConditions (HALeanSpec.stepEnv ctx r) cs = some true then .seq th false :: .seq as c :: rest
          else (el.map fun body => .seq body false :: .seq as c :: rest).getD (.seq as c :: rest) },
          [], ctx) := by
  unfold step
  simp only [h]
  simp [step.run, HALeanSpec.stepEnv]
  split <;> rename_i hc <;> simp [hc] <;> (try cases el) <;> rfl

theorem step_choose_exact (ctx : ExecCtx) (r : Run) (opts : List (List Condition × List Action))
      (dflt : Option (List Action)) (as : List Action) (c : Bool) (rest : List Frame)
      (h : r.frames = .seq (.choose opts dflt :: as) c :: rest) :
      step ctx r =
        (.next { r with frames := HALeanSpec.chooseNext (HALeanSpec.stepEnv ctx r) opts dflt as c rest },
          [], ctx) := by
  unfold step
  simp only [h]
  simp [step.run, HALeanSpec.stepEnv, HALeanSpec.chooseNext]
  cases opts.find? (fun (cs, _) => testConditions { ctx.env with triggerId := some r.triggerId, vars := r.scopeVars } cs == some true) <;>
    cases dflt <;> rfl

/-- `cv.boolean` on each kind of value: the table `cvBoolField` defers to. -/
theorem cvBoolean_table :
    (∀ (b : Bool), Template.cvBoolean (.bool b) = some b)
    ∧ (∀ (i : Int), Template.cvBoolean (.int i) = some (i != 0))
    ∧ (∀ (f : Float), Template.cvBoolean (.float f) = some (f != 0))
    ∧ (∀ (s : String), Template.cvBoolean (.str s) = Template.cvBooleanText s)
    ∧ (∀ (v : Template.Value), (∀ b, v ≠ .bool b) → (∀ i, v ≠ .int i) → (∀ f, v ≠ .float f) →
        (∀ s, v ≠ .str s) → Template.cvBoolean v = none) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  intro v h1 h2 h3 h4
  cases v <;> first | rfl | exact absurd rfl (h1 _) | exact absurd rfl (h2 _) | exact absurd rfl (h3 _) | exact absurd rfl (h4 _)

/-- `if`, written with or without `continue_on_error`: the chosen branch runs with that flag. -/
theorem step_if_coe (ctx : ExecCtx) (r : Run) (coe : Bool) (cs : List Condition) (th : List Action)
    (el : Option (List Action)) (as : List Action) (c : Bool) (rest : List Frame)
    (h : r.frames = .seq (HALeanSpec.wrapCoe coe (.ifThen cs th el) :: as) c :: rest) :
    step ctx r =
      (.next { r with frames :=
        if testConditions (HALeanSpec.stepEnv ctx r) cs = some true then .seq th coe :: .seq as c :: rest
        else (el.map fun body => .seq body coe :: .seq as c :: rest).getD (.seq as c :: rest) },
        [], ctx) := by
  cases coe
  · exact step_if_exact ctx r cs th el as c rest h
  · unfold step
    simp only [h, HALeanSpec.wrapCoe]
    simp [step.run, HALeanSpec.stepEnv]
    split <;> rename_i hc <;> simp [hc] <;> (try cases el) <;> rfl

/-- `choose`, written with or without `continue_on_error`. -/
theorem step_choose_coe (ctx : ExecCtx) (r : Run) (coe : Bool)
    (opts : List (List Condition × List Action)) (dflt : Option (List Action)) (as : List Action)
    (c : Bool) (rest : List Frame)
    (h : r.frames = .seq (HALeanSpec.wrapCoe coe (.choose opts dflt) :: as) c :: rest) :
    step ctx r =
      (.next { r with frames := HALeanSpec.chooseNextC coe (HALeanSpec.stepEnv ctx r) opts dflt as c rest },
        [], ctx) := by
  cases coe <;>
  · unfold step
    simp only [h, HALeanSpec.wrapCoe]
    simp [step.run, HALeanSpec.stepEnv, HALeanSpec.chooseNextC]
    cases opts.find? (fun (cs, _) => testConditions { ctx.env with triggerId := some r.triggerId, vars := r.scopeVars } cs == some true) <;>
      cases dflt <;> rfl

theorem step_while_exit (ctx : ExecCtx) (r : Run) (i : Nat) (cs : List Condition) (body : List Action)
      (c : Bool) (ov : Option Template.Value) (rest : List Frame)
      (h : r.frames = .repeatWhile i cs body c ov :: rest)
      (hc : testConditions { HALeanSpec.stepEnv ctx r with
        vars := ("repeat", repeatVar (i + 1) none none) :: r.vars } cs ≠ some true) :
      step ctx r = (.next { r with frames := rest }, [], ctx) := by
  unfold step
  simp only [h]
  simp only [HALeanSpec.stepEnv] at hc
  simp [hc]

theorem step_until_exit (ctx : ExecCtx) (r : Run) (i : Nat) (cs : List Condition) (body : List Action)
      (c : Bool) (ov : Option Template.Value) (rest : List Frame)
      (h : r.frames = .repeatUntil i cs body c ov :: rest) (hi : i ≠ 0)
      (hc : testConditions (HALeanSpec.stepEnv ctx r) cs ≠ some false) :
      step ctx r = (.next { r with frames := rest }, [], ctx) := by
  unfold step
  simp only [h]
  simp only [HALeanSpec.stepEnv] at hc
  simp [hi, hc]

theorem stateMatch_values (vs : List Json) (v : Json) :
    StateMatch.matches { values := some vs, invert := false } v = vs.any (pyJsonEq · v) := by
  simp [StateMatch.matches]

theorem processStateMatch_arr (xs : Array Json) (i : Bool) :
    processStateMatch (.arr xs) i = { values := some xs.toList, invert := i } := by
  simp [processStateMatch]

theorem compile_static (raw : String) (h : Template.isTemplateString raw = false) :
    Template.compile raw = .ok { src := raw.trim, isStatic := true, nodes := [.text raw.trim] } := by
  simp [Template.compile, h]; rfl

theorem templateCond_static_full (raw : String) (h : Template.isTemplateString raw = false) :
    Template.compile raw = .ok { src := raw.trim, isStatic := true, nodes := [.text raw.trim] } ∧
    ∀ (nm : List String) (t : Template.Tmpl), compileTemplate raw nm = .ok t →
      ∀ (env : CondEnv), evalCond env (.template t) = .ok (some (raw.trim.toLower == "true")) := by
  refine ⟨compile_static raw h, fun nm t ht env => ?_⟩
  have hc := compile_static raw h
  unfold compileTemplate at ht
  simp only [hc, bind, Except.bind, pure, Except.pure] at ht
  have ht2 : t = { src := raw.trim, isStatic := true, nodes := [Template.Node.text raw.trim] } := by
    split at ht
    · simp at ht; exact ht.symm
    · simp [throw, throwThe, MonadExcept.throw] at ht
  subst ht2
  have := templateCond_static env { src := raw.trim, isStatic := true, nodes := [Template.Node.text raw.trim] } rfl
  simp only [evalCond, this]

/-- A boolean key is read as `cv.boolean` reads it. -/
theorem cvBoolField_iff (j : Json) (k : String) (b : Bool) :
    cvBoolField j k = .ok b ↔
      (field? j k = none ∧ b = false) ∨
      ∃ v, field? j k = some v ∧ Template.cvBoolean (Template.Value.ofJson v) = some b := by
  unfold cvBoolField
  cases hf : field? j k with
  | none => simp [pure, Except.pure, eq_comm]
  | some v =>
    cases hc : Template.cvBoolean (Template.Value.ofJson v) with
    | none => simp [hc, throw, throwThe, MonadExceptOf.throw]
    | some c => simp [hc, pure, Except.pure, eq_comm]

end HALean.Automation
