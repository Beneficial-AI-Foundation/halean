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

-- Review 2: the third conjunct of the proposed replacement (when no listener does anything on
-- receipt and nothing is queued, those are the only deliveries) is skipped: it needs a new
-- induction over the dispatch loop and is not proved.
/--PRIMARY SPEC
When no delivery is in progress, a successful state write, with a context given, inherited or made
for it, first delivers its `state_changed` (or `state_reported`) event, with that context, origin
LOCAL and the write's time, to every listener present that should get it, once each in that first
round, before any other event is delivered, as long as the core does not reject the operation. (This
is about deliveries only: a listener's own actions, such as a service call it makes, can run, and
its errors can be logged, before the next listener receives the event; the events they fire wait in
the bus's queue, and a coroutine listener's steps after it first suspends run later, in its task.)
The driver's `set` operation is that action at the core's fuel.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.set_delivers_first : Prop :=
  -- (A) any state write when nothing is dispatching, whatever its context argument
  (∀ (n : Nat) (env : Env) (h : Hass) (eid : String) (st : HALean.Template.Value)
    (attrs : Option Lean.Json) (force : Bool) (c : CtxArg) (sm : StateMachine) (ev : SMEvent),
    h.bus.dispatching = false →
    h.states.asyncSet eid st attrs force (some (h.ctxOr (resolveCtx env c) env.now).2)
      (utcMicrosOfTimestamp (timestampOf env.now)) = .ok (sm, [ev]) →
    NoUnsup (runAction (n + 3) env h (.set eid st attrs force c)).2.1 →
    ∃ E : Event, E.eventType = ev.eventType ∧ E.data = ev.dataJson ∧
      E.context = (h.ctxOr (resolveCtx env c) env.now).2 ∧
      E.origin = .local ∧ E.timeFiredTimestamp = timestampOf env.now ∧
      (deliverable (some ev.dataJson) h.bus.onceRemoved
        (snapshot h.bus.listeners ev.eventType)).map (fun j => (j.key, j.listener, E)) <+:
      deliveries (runAction (n + 3) env h (.set eid st attrs force c)).2.1) ∧
  -- (B) the driver's `set` operation is that action at the core's fuel
  (∀ (now : Nat) (h : Hass) (eid : String) (st : HALean.Template.Value) (attrs : Option Lean.Json)
    (force : Bool) (c : CtxArg),
    (step now h (.act (.set eid st attrs force c))).1 = (runAction FUEL { now } h (.set eid st attrs force c)).1 ∧
    (step now h (.act (.set eid st attrs force c))).2.1 = (runAction FUEL { now } h (.set eid st attrs force c)).2.1)

end HALean.Core.Hass
