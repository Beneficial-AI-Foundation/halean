/-
  Conditions (secondary specs: used by the proofs of other specs)

  How `and`, `or`, `not` and lists of conditions combine, exactly as Home Assistant does.

  Each spec is stated in the namespace of the code it is about, so names read as in the code.
-/
import CODE.HALean
import SPEC.HALeanSpec.Definitions.Conditions
import SPEC.HALeanSpec.Definitions.Engine
import SPEC.HALeanSpec.Definitions.EntityIds
import SPEC.HALeanSpec.Definitions.EventBus
import SPEC.HALeanSpec.Definitions.Hass
import SPEC.HALeanSpec.Definitions.Helpers
import SPEC.HALeanSpec.Definitions.ServiceRegistry
import SPEC.HALeanSpec.Definitions.Text

namespace HALean.Automation
open Lean

/--SECONDARY SPEC
An `and` condition (given the errors collected so far) is true exactly when no error was collected
and none of its conditions is false or fails. Disabled conditions inside it are skipped, as in
Home Assistant.
-/
def _root_.HALeanSpec.condition_and_true_exact : Prop :=
  ∀ (env : CondEnv) (cs : List Condition) (errs : List String),
    evalAnd env cs errs = .ok (some true) ↔
    errs = [] ∧ ∀ c ∈ cs, ∃ r, evalCond env c = .ok r ∧ r ≠ some false

end HALean.Automation

namespace HALean.Automation
open Lean

/--SECONDARY SPEC
An `and` condition is false exactly when one of its conditions is false (even if another one
failed), and it never comes out as "disabled".
-/
def _root_.HALeanSpec.condition_and_false_exact : Prop :=
  (∀ (env : CondEnv) (cs : List Condition) (errs : List String),
    evalAnd env cs errs = .ok (some false) ↔ ∃ c ∈ cs, evalCond env c = .ok (some false))
  ∧ (∀ (env : CondEnv) (cs : List Condition) (errs : List String),
    evalAnd env cs errs ≠ .ok none)

/--SECONDARY SPEC
An automation's conditions pass exactly when none of them is false and none of them fails with an
error. When the automation is triggered and its variables render, a failing condition list stops
the trigger without changing the engine (only a debug log line is written), and a passing one lets
the run-mode decision start the run.
-/
def _root_.HALeanSpec.automation_conditions_exact : Prop :=
  (∀ (env : CondEnv) (cs : List Condition),
    checkAutomationConditions env cs = true ↔
    ∀ c ∈ cs, ∃ r, evalCond env c = .ok r ∧ r ≠ some false)
  ∧ (∀ (ai : Nat) (tv : TriggerVars) (e : Engine) (acc : List Cmd) (a : Automation)
       (runVars vars : List (String × Template.Value)),
      e.automations[ai]? = some a →
      renderVariables (ownEnv e tv) (ownVars a tv) = .ok runVars →
      renderVariables (trigEnv e ai a tv runVars) a.variables = .ok vars →
      checkAutomationConditions (condEnvOf e tv vars) a.conditions = false →
      (triggerAutomation ai tv).run (e, acc) =
        ((), (e, acc ++ [.log "debug" s!"{a.alias}: conditions not met"])))
  ∧ (∀ (ai : Nat) (tv : TriggerVars) (e : Engine) (acc : List Cmd) (a : Automation)
       (runVars vars : List (String × Template.Value)),
      e.automations[ai]? = some a →
      renderVariables (ownEnv e tv) (ownVars a tv) = .ok runVars →
      renderVariables (trigEnv e ai a tv runVars) a.variables = .ok vars →
      checkAutomationConditions (condEnvOf e tv vars) a.conditions = true →
      admit a.mode a.maxRuns (runsOf e ai).length = .start →
      (triggerAutomation ai tv).run (e, acc) =
        (drive (newRun e ai a tv vars .ready)).run
          (withRun e ai (newRun e ai a tv vars .ready),
           acc ++ [.automationTriggered a.id a.alias tv.description]))

/--SECONDARY SPEC
An `or` condition (given the errors collected so far) is true exactly when one of its conditions
is true; it is false exactly when no error was collected and none of its conditions is true or
fails; it never comes out as "disabled". The condition checker evaluates an `or` condition by
exactly this function.
-/
def _root_.HALeanSpec.condition_or_exact : Prop :=
  ((∀ (env : CondEnv) (cs : List Condition) (errs : List String),
    evalOr env cs errs = .ok (some true) ↔ ∃ c ∈ cs, evalCond env c = .ok (some true))
  ∧ (∀ (env : CondEnv) (cs : List Condition) (errs : List String),
    evalOr env cs errs = .ok (some false) ↔
    errs = [] ∧ ∀ c ∈ cs, ∃ r, evalCond env c = .ok r ∧ r ≠ some true)
  ∧ (∀ (env : CondEnv) (cs : List Condition) (errs : List String),
    evalOr env cs errs ≠ .ok none))
  ∧ (∀ (env : CondEnv) (cs : List Condition), evalCond env (.or cs) = evalOr env cs [])

end HALean.Automation
