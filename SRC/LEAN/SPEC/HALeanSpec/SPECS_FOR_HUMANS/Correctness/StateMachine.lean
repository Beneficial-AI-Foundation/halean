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
nothing except its "last reported" time, and the only event fired is `state_reported`. "The
attributes it already has" means attributes that HALean's model of Python equality (`attrsEq`, built
on a `partial` function) finds equal; that identical attributes always compare equal is tested, not
proved. A write given no context also uses up a fresh context id. This is stated on
`async_set_internal`; `hass.states.async_set` reaches it with the lower-cased id and `attributes or
{}`.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.set_same_only_reports : Prop :=
  (∀ (sm : StateMachine) (eid st : String) (attrs : Option Json) (ctx : Option Context) (now : Int)
    (o : State), sm.lookup eid = some o → o.state = st → attrsEq o.attributes attrs = true →
    ∃ (c : Context), sm.asyncSetInternal eid st attrs false ctx now
      = .ok ({ sm with states := sm.states.map (fun p => if p.1 == eid then (eid, { o with lastReported := now }) else p),
                       freshCount := if ctx.isSome then sm.freshCount else sm.freshCount + 1 },
             [.stateReported eid now o.lastReported { o with lastReported := now } c now]))
  ∧ HALeanSpec.asyncSet_bridge

end HALean.Core.StateMachine

namespace HALean.Core.StateMachine
open Lean

/--PRIMARY SPEC
Successfully setting the state of one entity stores that entity and leaves every other entity
unchanged. Through `async_set` the entity is stored under its lower-case id.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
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
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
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
The list of entity ids of a domain contains exactly the stored entities of that domain, in the order
they were added, each paired with its stored state. Setting a new entity adds its (lower-case) id at
the end, setting an existing one keeps its place, and removing one deletes it in place; for an ASCII
domain, `async_entity_ids(domain)` and `async_all(domain)` give these lists for the lower-cased
domain. (Non-ASCII domains are outside the model, which refuses them as unsupported.)
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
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
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.remove_then_get_none : Prop :=
  ∀ (sm sm' : StateMachine) (eid : String) (ctx : Option Context) (now : Int) (b : Bool) (evs : List SMEvent) (hlow : lowerAscii eid = eid) (h : sm.asyncRemove eid ctx now = .ok (b, sm', evs)),
    sm'.get eid = .ok none

end HALean.Core.StateMachine

namespace HALean.Core.StateMachine
open Lean

/--PRIMARY SPEC
After an entity id (lower-case ASCII) is successfully reserved, it is reported as not available.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.reserve_then_unavailable : Prop :=
  ∀ (sm sm' : StateMachine) (eid : String) (hasc : isAscii eid = true) (hlow : lowerAscii eid = eid) (h : sm.asyncReserve eid = .ok sm'),
    sm'.asyncAvailable eid = .ok false

end HALean.Core.StateMachine

namespace HALean.Core.StateMachine
open Lean HALean.Template

/--PRIMARY SPEC
After a successful `async_set` of a lower-case id, `get` returns a state whose value is the text of
the given state (HALean's `pyStr`, its model of Python's `str()`, which is tested, not proved, to
match Python; for some floats it prints more digits than Python does, for example 2⁻²⁴) and whose
attributes are the given ones (`attributes or {}`), unless the old attributes were kept because
HALean's model of Python equality (`attrsEq`, built on a `partial` function) finds them equal. (This
assumes the stored attributes are dicts, which holds in every machine built from the empty one by
`async_set`, `async_remove` and `async_reserve`.)
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.set_then_get : Prop :=
  (∀ (sm sm' : StateMachine) (eid : String) (v : HALean.Template.Value) (st : String) (attrs : Option Json)
     (force : Bool) (ctx : Option Context) (ts : Int) (evs : List SMEvent),
     lowerAscii eid = eid → (∀ k s, (k, s) ∈ sm.states → ∃ kvs, s.attributes = .obj kvs) →
     pyStr v = .ok st → sm.asyncSet eid v attrs force ctx ts = .ok (sm', evs) →
     ∃ s, sm'.get eid = .ok (some s) ∧ s.state = st ∧
       (s.attributes = HALeanSpec.normAttrs attrs ∨
         ∃ o, sm.lookup eid = some o ∧ s.attributes = o.attributes ∧
           attrsEq o.attributes (some (HALeanSpec.normAttrs attrs)) = true))
  -- the assumption holds in every machine the write operations build: stored attributes are dicts
  ∧ ((∀ k s, (k, s) ∈ ({} : StateMachine).states → ∃ kvs, s.attributes = .obj kvs)
    ∧ (∀ (sm sm' : StateMachine) (eid : String) (v : HALean.Template.Value) (attrs : Option Json) (force : Bool)
        (ctx : Option Context) (ts : Int) (evs : List SMEvent),
        (∀ k s, (k, s) ∈ sm.states → ∃ kvs, s.attributes = .obj kvs) →
        sm.asyncSet eid v attrs force ctx ts = .ok (sm', evs) →
        ∀ k s, (k, s) ∈ sm'.states → ∃ kvs, s.attributes = .obj kvs)
    ∧ (∀ (sm sm' : StateMachine) (eid : String) (ctx : Option Context) (now : Int) (b : Bool)
        (evs : List SMEvent),
        (∀ k s, (k, s) ∈ sm.states → ∃ kvs, s.attributes = .obj kvs) →
        sm.asyncRemove eid ctx now = .ok (b, sm', evs) →
        ∀ k s, (k, s) ∈ sm'.states → ∃ kvs, s.attributes = .obj kvs)
    ∧ (∀ (sm sm' : StateMachine) (eid : String),
        (∀ k s, (k, s) ∈ sm.states → ∃ kvs, s.attributes = .obj kvs) →
        sm.asyncReserve eid = .ok sm' →
        ∀ k s, (k, s) ∈ sm'.states → ∃ kvs, s.attributes = .obj kvs))

end HALean.Core.StateMachine

namespace HALean.Core.StateMachine
open Lean

/--PRIMARY SPEC
`async_remove` succeeds on every ASCII entity id, whether or not the entity exists.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.remove_succeeds : Prop :=
  ∀ (sm : StateMachine) (eid : String) (ctx : Option Context) (now : Int),
    HALean.Core.isAscii eid = true → ∃ r, sm.asyncRemove eid ctx now = .ok r

end HALean.Core.StateMachine

namespace HALean.Core.StateMachine
open Lean HALean.Template

/--PRIMARY SPEC
Setting an entity to the state it already has, without forcing an update (`force_update`), never
moves its "last changed" time, whatever happens to its attributes. This holds for `async_set`,
which looks the entity up by its lower-case id.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.set_same_state_keeps_last_changed : Prop :=
  (∀ (sm sm' : StateMachine) (eid st : String) (attrs : Option Json) (ctx : Option Context) (now : Int) (o : State) (evs : List SMEvent) (hold : sm.lookup eid = some o) (hst : o.state = st) (h : sm.asyncSetInternal eid st attrs false ctx now = .ok (sm', evs)),
    ∃ s, sm'.lookup eid = some s ∧ s.lastChanged = o.lastChanged)
  ∧ HALeanSpec.asyncSet_bridge

end HALean.Core.StateMachine

namespace HALean.Core.StateMachine
open Lean HALean.Template

/--PRIMARY SPEC
A forced `async_set` (`force_update`) is always a change: it fires exactly one event,
`state_changed`, and the stored state's last-changed and last-updated times are the time of the
write.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.force_changes : Prop :=
  ∀ (sm sm' : StateMachine) (eid : String) (v : HALean.Template.Value) (attrs : Option Json) (ctx : Option Context)
    (ts : Int) (evs : List SMEvent),
    sm.asyncSet eid v attrs true ctx ts = .ok (sm', evs) →
    (∃ ev, evs = [ev] ∧ ev.eventType = EVENT_STATE_CHANGED) ∧
    ∃ s, sm'.lookup (lowerAscii eid) = some s ∧ s.lastChanged = ts ∧ s.lastUpdated = ts

end HALean.Core.StateMachine

namespace HALean.Core.StateMachine
open Lean HALean.Template

/--PRIMARY SPEC
A successful `async_set` fires exactly one event, at the write's time, with the given context (or
the next fresh one). It is `state_reported` only for an unforced write of the state the entity
already has; otherwise it is `state_changed`, carrying the old state and the state now stored under
the lower-case id.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.set_fires_its_event : Prop :=
  ∀ (sm sm' : StateMachine) (eid : String) (v : Value) (attrs : Option Json) (force : Bool)
    (ctx : Option Context) (ts : Int) (evs : List SMEvent),
    sm.asyncSet eid v attrs force ctx ts = .ok (sm', evs) →
    ∃ ev, evs = [ev] ∧ ev.timeFired = ts ∧
      (∀ c, ctx = some c → ev.context = c) ∧ (ctx = none → ev.context = sm.freshContext.1) ∧
      ((ev.eventType = EVENT_STATE_REPORTED ∧ force = false ∧
          ∃ o st, pyStr v = .ok st ∧ sm.lookup (lowerAscii eid) = some o ∧ o.state = st) ∨
       (∃ c s, ev = .stateChanged (lowerAscii eid) (sm.lookup (lowerAscii eid)) (some s) c ts ∧
          sm'.lookup (lowerAscii eid) = some s))

end HALean.Core.StateMachine

namespace HALean.Core.StateMachine
open Lean HALean.Template

/--PRIMARY SPEC
For a lower-case ASCII id, `async_available` is true exactly when the id is neither stored nor
reserved; reserving succeeds exactly when it is available, and changes no stored state.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.reserve_available_exact : Prop :=
  ∀ (sm : StateMachine) (eid : String), HALean.Core.isAscii eid = true → lowerAscii eid = eid →
    sm.asyncAvailable eid = .ok ((sm.lookup eid).isNone && !sm.reservations.contains eid)
    ∧ ((∃ sm', sm.asyncReserve eid = .ok sm') ↔ sm.asyncAvailable eid = .ok true)
    ∧ (∀ sm', sm.asyncReserve eid = .ok sm' → sm'.states = sm.states ∧ eid ∈ sm'.reservations)

end HALean.Core.StateMachine
