/-
  The automation engine: the run-count invariant.

  Definitions used only to state specs (moved here from the proof files, with
  their names and namespaces unchanged, so the proofs and the specs share them).
-/
import CODE.HALean.Automation.Engine

namespace HALean.Automation
open Lean

/-- How many live runs an automation may have. -/
def cap (a : Automation) : Nat :=
  match a.mode with
  | .single | .restart => 1
  | .queued | .parallel => a.maxRuns

end HALean.Automation

namespace HALean.Automation
open Lean

/-- Every automation has `max ≥ 1` and at most `cap` live runs. -/
def Bounded (e : Engine) : Prop :=
  ∀ ai a, e.automations[ai]? = some a → 1 ≤ a.maxRuns ∧ (runsOf e ai).length ≤ cap a

end HALean.Automation

namespace HALean.Automation
open Lean

/-- The invariant: no script entities, and `Bounded`. -/
def Inv (e : Engine) : Prop := e.scripts = [] ∧ Bounded e

end HALean.Automation

namespace HALean.Automation
open Lean

/-- `m` keeps the invariant (whatever it returns). Irreducible, so that
`intro` never looks inside. -/
@[irreducible] def Pres {α : Type} (m : EM α) : Prop := ∀ s, Inv s.1 → Inv (m.run s).2.1

end HALean.Automation

namespace HALean.Automation
open Lean

/-- Every handler of `h` keeps the invariant. -/
structure HPres (h : Handlers) : Prop where
  drive : ∀ r, Pres (h.drive r)
  finishRun : ∀ r x, Pres (h.finishRun r x)
  releaseQueue : ∀ ai, Pres (h.releaseQueue ai)
  finishBranch : ∀ p k x, Pres (h.finishBranch p k x)
  answer : ∀ c x, Pres (h.answer c x)
  continueNow : ∀ c, Pres (h.continueNow c)
  stopRun : ∀ id b, Pres (h.stopRun id b)
  cancelRun : ∀ id, Pres (h.cancelRun id)
  startScript : ∀ ai vs c st, Pres (h.startScript ai vs c st)
  callLocal : ∀ c ops, Pres (h.callLocal c ops)

end HALean.Automation

namespace HALean.Automation
open Lean

/-- What the theorem asks of an input: an `init` gives every automation a
`max` of at least 1 (the decoder gives at least 2, as HA does). -/
def Input.ok : Input → Prop
  | .init autos .. => ∀ a ∈ autos, 1 ≤ a.maxRuns
  | _ => True

end HALean.Automation
