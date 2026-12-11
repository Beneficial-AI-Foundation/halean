/-
  State machine (secondary specs: used by the proofs of other specs)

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
open Lean HALean.Template

/--SECONDARY SPEC
`hass.states.async_set` succeeds exactly when the id is ASCII, `str()` of the new state succeeds
with at most 255 characters, and `async_set_internal` succeeds on the lower-cased id, that string
and `attributes or {}`; it then gives the same result.
-/
def _root_.HALeanSpec.asyncSet_bridge : Prop :=
  ∀ (sm : StateMachine) (eid : String) (v : Value) (attrs : Option Json) (force : Bool)
    (ctx : Option Context) (ts : Int) (r : StateMachine × List SMEvent),
    sm.asyncSet eid v attrs force ctx ts = .ok r ↔
      HALean.Core.isAscii eid = true ∧ ∃ st, pyStr v = .ok st ∧ st.length ≤ MAX_LENGTH_STATE_STATE ∧
        sm.asyncSetInternal (lowerAscii eid) st (some (HALeanSpec.normAttrs attrs)) force ctx ts = .ok r

/--SECONDARY SPEC
A forced `async_set` (`force_update`) is always a change: every event it fires is `state_changed`,
and the stored state's "last changed" and "last updated" times are the time of the write.
-/
def _root_.HALeanSpec.force_changes : Prop :=
  ∀ (sm sm' : StateMachine) (eid : String) (v : HALean.Template.Value) (attrs : Option Json) (ctx : Option Context)
    (ts : Int) (evs : List SMEvent),
    sm.asyncSet eid v attrs true ctx ts = .ok (sm', evs) →
    (∀ ev ∈ evs, ev.eventType = EVENT_STATE_CHANGED) ∧
    ∃ s, sm'.lookup (lowerAscii eid) = some s ∧ s.lastChanged = ts ∧ s.lastUpdated = ts

/--SECONDARY SPEC
For a lower-case ASCII id, `async_available` is true exactly when the id is neither stored nor
reserved; reserving succeeds exactly when it is available, and changes no stored state.
-/
def _root_.HALeanSpec.reserve_available_exact : Prop :=
  ∀ (sm : StateMachine) (eid : String), HALean.Core.isAscii eid = true → lowerAscii eid = eid →
    sm.asyncAvailable eid = .ok ((sm.lookup eid).isNone && !sm.reservations.contains eid)
    ∧ ((∃ sm', sm.asyncReserve eid = .ok sm') ↔ sm.asyncAvailable eid = .ok true)
    ∧ (∀ sm', sm.asyncReserve eid = .ok sm' → sm'.states = sm.states ∧ eid ∈ sm'.reservations)

/--SECONDARY SPEC
Setting an entity to the state it already has, without forcing an update (`force_update`), never
moves its "last changed" time, whatever happens to its attributes. This holds for `async_set`,
which looks the entity up by its lower-case id.
-/
def _root_.HALeanSpec.set_same_state_keeps_last_changed : Prop :=
  (∀ (sm sm' : StateMachine) (eid st : String) (attrs : Option Json) (ctx : Option Context) (now : Int) (o : State) (evs : List SMEvent) (hold : sm.lookup eid = some o) (hst : o.state = st) (h : sm.asyncSetInternal eid st attrs false ctx now = .ok (sm', evs)),
    ∃ s, sm'.lookup eid = some s ∧ s.lastChanged = o.lastChanged)
  ∧ HALeanSpec.asyncSet_bridge

end HALean.Core.StateMachine
