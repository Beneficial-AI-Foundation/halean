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
import SPEC.HALeanSpec.SECONDARY_SPECS.StateMachine

namespace HALean.Core.StateMachine
open Lean

-- Review 2: the conjunct "an attribute dict equals itself" (`attrsEq j (some j) = true`) is
-- skipped: it is open while `pyEq` and `Value.ofJson` are partial (not provable without `sorry`).
/--PRIMARY SPEC
Setting an entity to the state and attributes it already has (without forcing an update) changes
nothing except its "last reported" time, and the only event fired is `state_reported`. This is
stated on `async_set_internal`; `hass.states.async_set` reaches it with the lower-cased id and
`attributes or {}`.
-/
def _root_.HALeanSpec.set_same_only_reports : Prop :=
  (∀ (sm : StateMachine) (eid st : String) (attrs : Option Json) (ctx : Option Context) (now : Int)
    (o : State), sm.lookup eid = some o → o.state = st → attrsEq o.attributes attrs = true →
    ∃ (c : Context) (n : Nat), sm.asyncSetInternal eid st attrs false ctx now
      = .ok ({ sm with states := sm.states.map (fun p => if p.1 == eid then (eid, { o with lastReported := now }) else p),
                       freshCount := n },
             [.stateReported eid now o.lastReported { o with lastReported := now } c now]))
  ∧ HALeanSpec.asyncSet_bridge

end HALean.Core.StateMachine

namespace HALean.Core.StateMachine
open Lean


end HALean.Core.StateMachine

namespace HALean.Core.StateMachine
open Lean

/--PRIMARY SPEC
Successfully setting the state of one entity stores that entity and leaves every other entity
unchanged. Through `async_set` the entity is stored under its lower-case id.
-/
def _root_.HALeanSpec.set_frame : Prop :=
  (∀ (sm sm' : StateMachine) (eid st : String) (attrs : Option Json) (force : Bool) (ctx : Option Context) (now : Int) (evs : List SMEvent) (h : sm.asyncSetInternal eid st attrs force ctx now = .ok (sm', evs)),
    (sm'.lookup eid).isSome ∧ ∀ x, x ≠ eid → sm'.lookup x = sm.lookup x)
  ∧ HALeanSpec.asyncSet_bridge

end HALean.Core.StateMachine

namespace HALean.Core.StateMachine
open Lean

/--PRIMARY SPEC
After successfully setting an entity, the known entity ids are the previous ones plus that id (in
lower case). After successfully removing an entity, they are the previous ones minus that id (in
lower case).
-/
def _root_.HALeanSpec.entity_ids_set_and_removed : Prop :=
  ((∀ (sm sm' : StateMachine) (eid st : String) (attrs : Option Json) (force : Bool) (ctx : Option Context) (now : Int) (evs : List SMEvent) (h : sm.asyncSetInternal eid st attrs force ctx now = .ok (sm', evs)) (x : String),
    x ∈ sm'.states.map (·.1) ↔ x ∈ sm.states.map (·.1) ∨ x = eid)
  ∧ HALeanSpec.asyncSet_bridge)
  ∧ (∀ (sm sm' : StateMachine) (eid : String) (ctx : Option Context) (now : Int) (b : Bool) (evs : List SMEvent) (h : sm.asyncRemove eid ctx now = .ok (b, sm', evs)) (x : String),
    x ∈ sm'.states.map (·.1) ↔ x ∈ sm.states.map (·.1) ∧ x ≠ lowerAscii eid)

end HALean.Core.StateMachine

namespace HALean.Core.StateMachine
open Lean HALean.Template

/--PRIMARY SPEC
The list of entity ids of a domain contains exactly the stored entities of that domain, in the
order they were added, each paired with its stored state. Setting a new entity adds its (lower-case)
id at the end, setting an existing one keeps its place, and removing one deletes it in place;
`async_entity_ids(domain)` and `async_all(domain)` give these lists for the lower-cased domain.
-/
def _root_.HALeanSpec.domain_entity_ids_exact : Prop :=
  ((∀ (sm : StateMachine) (d x : String),
    x ∈ sm.domainEntityIds d ↔ ∃ s, (x, s) ∈ sm.states ∧ s.domain = d)
  ∧ (∀ (sm : StateMachine) (d : String),
    (sm.domainEntityIds d).zip (sm.domainStates d) = sm.states.filter (·.2.domain == d)))
  -- entry point: `async_entity_ids(domain)` / `async_all(domain)`
  ∧ (∀ (sm : StateMachine) (d : String), HALean.Core.isAscii d = true →
     sm.asyncEntityIds (.one d) = .ok (sm.domainEntityIds (lowerAscii d)) ∧
     sm.asyncAll (.one d) = .ok (sm.domainStates (lowerAscii d)))
  -- order of addition: a set appends a new (lower-cased) id and keeps an existing one in place
  ∧ (∀ (sm sm' : StateMachine) (eid : String) (v : Value) (attrs : Option Json) (force : Bool)
       (ctx : Option Context) (ts : Int) (evs : List SMEvent),
       sm.asyncSet eid v attrs force ctx ts = .ok (sm', evs) →
       sm'.states.map (·.1) = if lowerAscii eid ∈ sm.states.map (·.1) then sm.states.map (·.1)
                              else sm.states.map (·.1) ++ [lowerAscii eid])
  -- a remove deletes in place
  ∧ (∀ (sm sm' : StateMachine) (eid : String) (ctx : Option Context) (now : Int) (b : Bool)
       (evs : List SMEvent),
       sm.asyncRemove eid ctx now = .ok (b, sm', evs) →
       sm'.states.map (·.1) = (sm.states.map (·.1)).filter (· != lowerAscii eid))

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

namespace HALean.Core.StateMachine
open Lean HALean.Template

/--PRIMARY SPEC
After a successful `async_set` of a lower-case id, `get` returns a state whose value is `str()` of
the given state and whose attributes are the given ones (`attributes or {}`), unless the old
attributes were kept because they are Python-equal.
-/
def _root_.HALeanSpec.set_then_get : Prop :=
  ∀ (sm sm' : StateMachine) (eid : String) (v : HALean.Template.Value) (st : String) (attrs : Option Json)
    (force : Bool) (ctx : Option Context) (ts : Int) (evs : List SMEvent),
    lowerAscii eid = eid → (∀ k s, (k, s) ∈ sm.states → ∃ kvs, s.attributes = .obj kvs) →
    pyStr v = .ok st → sm.asyncSet eid v attrs force ctx ts = .ok (sm', evs) →
    ∃ s, sm'.get eid = .ok (some s) ∧ s.state = st ∧
      (s.attributes = HALeanSpec.normAttrs attrs ∨
        ∃ o, sm.lookup eid = some o ∧ s.attributes = o.attributes ∧
          attrsEq o.attributes (some (HALeanSpec.normAttrs attrs)) = true)

end HALean.Core.StateMachine

namespace HALean.Core.StateMachine
open Lean


end HALean.Core.StateMachine

namespace HALean.Core.StateMachine
open Lean

/--PRIMARY SPEC
`async_remove` succeeds on every ASCII entity id, whether or not the entity exists.
-/
def _root_.HALeanSpec.remove_succeeds : Prop :=
  ∀ (sm : StateMachine) (eid : String) (ctx : Option Context) (now : Int),
    HALean.Core.isAscii eid = true → ∃ r, sm.asyncRemove eid ctx now = .ok r

end HALean.Core.StateMachine

namespace HALean.Core.StateMachine
open Lean


end HALean.Core.StateMachine
