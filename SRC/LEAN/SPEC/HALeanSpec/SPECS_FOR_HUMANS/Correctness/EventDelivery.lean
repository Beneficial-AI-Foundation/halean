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
While the event bus is delivering an event, nothing a listener or service handler does (firing
events, writing or removing states, calling or registering services, starting tasks, resolving
futures, at any nesting) delivers an event right away: it is queued, the delivery in progress
continues, and no run-once listener is used up.
-/
def _root_.HALeanSpec.hass_quiet_while_dispatching : Prop :=
  ∀ (n : Nat),
    (∀ now h q, h.bus.dispatching = true →
    Quiet h (fireInternal n now h q).1 (fireInternal n now h q).2.1) ∧
    (∀ now h qs, h.bus.dispatching = true →
    Quiet h (fireList n now h qs).1 (fireList n now h qs).2.1) ∧
    (∀ env h as, h.bus.dispatching = true →
    Quiet h (runActions n env h as).1 (runActions n env h as).2.1) ∧
    (∀ env h a, h.bus.dispatching = true →
    Quiet h (runAction n env h a).1 (runAction n env h a).2.1) ∧
    (∀ env h a, h.bus.dispatching = true →
    Quiet h (callService n env h a).1 (callService n env h a).2.1)

end HALean.Core.Hass

namespace HALean.Core.Hass
open HALean.Core HALean.Core.EventBus

/--PRIMARY SPEC
A listener run during a delivery (a plain callback or an `async def`) receives the event before
the delivery goes on, and nothing else is delivered meanwhile, as long as the core does not reject
the operation.
-/
def _root_.HALeanSpec.runListener_deliveries : Prop :=
  ∀ (n now : Nat) (h : Hass) (job : Job) (ev : Event) (hd : h.bus.dispatching = true) (hu : NoUnsup (runListener n now h job ev).2.1),
    (runListener n now h job ev).1.bus.dispatching = true ∧
    (runListener n now h job ev).1.bus.onceRemoved = h.bus.onceRemoved ∧
    deliveries (runListener n now h job ev).2.1 = [(job.key, job.listener, ev)]

end HALean.Core.Hass

namespace HALean.Core.Hass
open HALean.Core HALean.Core.EventBus

/--PRIMARY SPEC
A listener job run during a delivery delivers the event only to itself (unless it is one of Home
Assistant's own internal listeners, or a run-once listener that already ran), and uses up only its
own run-once registration, as long as the core does not reject the operation.
-/
def _root_.HALeanSpec.runJob_deliveries : Prop :=
  ∀ (n now : Nat) (h : Hass) (job : Job) (ev : Event) (hd : h.bus.dispatching = true) (hu : NoUnsup (runJob n now h job ev).2.1),
    (runJob n now h job ev).1.bus.dispatching = true ∧
    (runJob n now h job ev).1.bus.onceRemoved =
    (if !job.system && job.once && !h.bus.onceRemoved.contains job.key
    then job.key :: h.bus.onceRemoved else h.bus.onceRemoved) ∧
    deliveries (runJob n now h job ev).2.1 =
    (if !job.system && !(job.once && h.bus.onceRemoved.contains job.key)
    then [(job.key, job.listener, ev)] else [])

end HALean.Core.Hass

namespace HALean.Core.Hass
open HALean.Core HALean.Core.EventBus

/--PRIMARY SPEC
A delivery hands the event to exactly the listeners that should get it (their filter passes, and a
run-once listener has not run yet), once each, in the order of the listener list taken when the
delivery started, as long as the core does not reject the operation.
-/
def _root_.HALeanSpec.dispatchLoop_deliveries : Prop :=
  ∀ (now : Nat) (q : Queued) (js : List Job),
    ∀ n h ev?, h.bus.dispatching = true →
    NoUnsup (dispatchLoop n now q h ev? js).2.1 →
    deliveries (dispatchLoop n now q h ev? js).2.1 =
    (deliverable q.data h.bus.onceRemoved js).map
    fun j => (j.key, j.listener, (ensureEvent h.bus q ev?).2)

end HALean.Core.Hass

namespace HALean.Core.Hass
open HALean.Core HALean.Core.EventBus

/--PRIMARY SPEC
When no delivery is in progress, firing an event first delivers it, with its type, data and
context, to every listener that should get it; everything those listeners cause comes after, as
long as the core does not reject the operation.
-/
def _root_.HALeanSpec.fireInternal_first : Prop :=
  ∀ (n now : Nat) (h : Hass) (q : Queued) (hd : h.bus.dispatching = false) (hu : NoUnsup (fireInternal (n + 1) now h q).2.1),
    ∃ E : Event,
    E.eventType = q.eventType ∧ E.data = q.data.getD (Lean.Json.mkObj []) ∧
    (∀ c, q.context = some c → E.context = c) ∧
    (deliverable q.data h.bus.onceRemoved (snapshot h.bus.listeners q.eventType)).map
    (fun j => (j.key, j.listener, E)) <+: deliveries (fireInternal (n + 1) now h q).2.1

end HALean.Core.Hass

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
