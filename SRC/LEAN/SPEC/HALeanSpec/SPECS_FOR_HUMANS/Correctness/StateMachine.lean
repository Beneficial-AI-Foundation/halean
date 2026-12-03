/-
  State machine

  Storing, removing and reserving entity states (`hass.states`).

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

namespace HALean.Core.StateMachine
open Lean

/--PRIMARY SPEC
Setting an entity to the state and attributes it already has (without forcing an update) changes
nothing except its "last reported" time, and the only event fired is `state_reported`.
-/
def _root_.HALeanSpec.set_same_only_reports : Prop :=
  ∀ (sm : StateMachine) (eid st : String) (attrs : Option Json) (ctx : Option Context) (now : Int) (o : State) (hold : sm.lookup eid = some o) (hst : o.state = st) (hattr : attrsEq o.attributes attrs = true),
    ∃ sm' c, sm.asyncSetInternal eid st attrs false ctx now
    = .ok (sm', [.stateReported eid now o.lastReported { o with lastReported := now } c now])
    ∧ sm'.lookup eid = some { o with lastReported := now }

end HALean.Core.StateMachine

namespace HALean.Core.StateMachine
open Lean

/--PRIMARY SPEC
Setting an entity to the state it already has never moves its "last changed" time, whatever
happens to its attributes.
-/
def _root_.HALeanSpec.set_same_state_keeps_last_changed : Prop :=
  ∀ (sm sm' : StateMachine) (eid st : String) (attrs : Option Json) (ctx : Option Context) (now : Int) (o : State) (evs : List SMEvent) (hold : sm.lookup eid = some o) (hst : o.state = st) (h : sm.asyncSetInternal eid st attrs false ctx now = .ok (sm', evs)),
    ∃ s, sm'.lookup eid = some s ∧ s.lastChanged = o.lastChanged

end HALean.Core.StateMachine

namespace HALean.Core.StateMachine
open Lean

/--PRIMARY SPEC
Successfully setting the state of one entity stores that entity and leaves every other entity
unchanged.
-/
def _root_.HALeanSpec.set_frame : Prop :=
  ∀ (sm sm' : StateMachine) (eid st : String) (attrs : Option Json) (force : Bool) (ctx : Option Context) (now : Int) (evs : List SMEvent) (h : sm.asyncSetInternal eid st attrs force ctx now = .ok (sm', evs)),
    (sm'.lookup eid).isSome ∧ ∀ x, x ≠ eid → sm'.lookup x = sm.lookup x

end HALean.Core.StateMachine

namespace HALean.Core.StateMachine
open Lean

/--PRIMARY SPEC
After successfully setting an entity, the known entity ids are the previous ones plus that id.
After successfully removing an entity, they are the previous ones minus that id (in lower case).
-/
def _root_.HALeanSpec.entity_ids_set_and_removed : Prop :=
  (∀ (sm sm' : StateMachine) (eid st : String) (attrs : Option Json) (force : Bool) (ctx : Option Context) (now : Int) (evs : List SMEvent) (h : sm.asyncSetInternal eid st attrs force ctx now = .ok (sm', evs)) (x : String),
    x ∈ sm'.states.map (·.1) ↔ x ∈ sm.states.map (·.1) ∨ x = eid)
  ∧ (∀ (sm sm' : StateMachine) (eid : String) (ctx : Option Context) (now : Int) (b : Bool) (evs : List SMEvent) (h : sm.asyncRemove eid ctx now = .ok (b, sm', evs)) (x : String),
    x ∈ sm'.states.map (·.1) ↔ x ∈ sm.states.map (·.1) ∧ x ≠ lowerAscii eid)

end HALean.Core.StateMachine

namespace HALean.Core.StateMachine
open Lean HALean.Template

/--PRIMARY SPEC
The list of entity ids of a domain contains exactly the stored entities of that domain, in the
order they were added, each paired with its stored state.
-/
def _root_.HALeanSpec.domain_entity_ids_exact : Prop :=
  (∀ (sm : StateMachine) (d x : String),
    x ∈ sm.domainEntityIds d ↔ ∃ s, (x, s) ∈ sm.states ∧ s.domain = d)
  ∧ (∀ (sm : StateMachine) (d : String),
    (sm.domainEntityIds d).zip (sm.domainStates d) = sm.states.filter (·.2.domain == d))

end HALean.Core.StateMachine

namespace HALean.Core.StateMachine
open Lean

/--PRIMARY SPEC
After an entity (given in lower case) is successfully removed, looking it up finds nothing.
-/
def _root_.HALeanSpec.remove_then_get_none : Prop :=
  ∀ (sm sm' : StateMachine) (eid : String) (ctx : Option Context) (now : Int) (b : Bool) (evs : List SMEvent) (hlow : lowerAscii eid = eid) (h : sm.asyncRemove eid ctx now = .ok (b, sm', evs)),
    sm'.get eid = .ok none

end HALean.Core.StateMachine

namespace HALean.Core.StateMachine
open Lean

/--PRIMARY SPEC
After an entity id (lower-case ASCII) is successfully reserved, it is reported as not available.
-/
def _root_.HALeanSpec.reserve_then_unavailable : Prop :=
  ∀ (sm sm' : StateMachine) (eid : String) (hasc : isAscii eid = true) (hlow : lowerAscii eid = eid) (h : sm.asyncReserve eid = .ok sm'),
    sm'.asyncAvailable eid = .ok false

end HALean.Core.StateMachine
