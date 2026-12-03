/-
  Event delivery

  The joined core (states, bus and services together): what is delivered, to whom and in which
  order.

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

namespace HALean.Core.Hass
open HALean.Core HALean.Core.EventBus

/--PRIMARY SPEC
When no delivery is in progress, a successful state write first delivers its `state_changed` (or
`state_reported`) event to every listener present that should get it, exactly once, before
anything those listeners cause, as long as the core does not reject the operation.
-/
def _root_.HALeanSpec.set_delivers_first : Prop :=
  ∀ (n : Nat) (env : Env) (h : Hass) (eid : String) (st : HALean.Template.Value) (attrs : Option Lean.Json) (force : Bool) (c : CtxArg) (ctx : Context) (sm : StateMachine) (ev : SMEvent) (hd : h.bus.dispatching = false) (hc : resolveCtx env c = some ctx) (hs : h.states.asyncSet eid st attrs force (some ctx) (utcMicrosOfTimestamp (timestampOf env.now)) = .ok (sm, [ev])) (hu : NoUnsup (runAction (n + 3) env h (.set eid st attrs force c)).2.1),
    ∃ E : Event,
    E.eventType = ev.eventType ∧ E.data = ev.dataJson ∧ E.context = ctx ∧
    (deliverable (some ev.dataJson) h.bus.onceRemoved
    (snapshot h.bus.listeners ev.eventType)).map (fun j => (j.key, j.listener, E)) <+:
    deliveries (runAction (n + 3) env h (.set eid st attrs force c)).2.1

end HALean.Core.Hass
