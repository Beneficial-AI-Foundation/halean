/-
  The joined core: deliveries, quiet dispatches and the ready queue.

  Definitions used only to state specs (moved here from the proof files, with
  their names and namespaces unchanged, so the proofs and the specs share them).
-/
import CODE.HALean.Core.Hass

namespace HALean.Core.Hass
open HALean.Core HALean.Core.EventBus

def NoDeliv (out : Out) : Prop := ∀ e ∈ out, e.isDelivery = false

end HALean.Core.Hass

namespace HALean.Core.Hass
open HALean.Core HALean.Core.EventBus

/-- What a script does while the bus is dispatching: the bus stays in the
dispatch, no once-listener is used up, nothing is delivered. -/
structure Quiet (h h' : Hass) (out : Out) : Prop where
  disp : h'.bus.dispatching = true
  once : h'.bus.onceRemoved = h.bus.onceRemoved
  nod : NoDeliv out

end HALean.Core.Hass

namespace HALean.Core.Hass
open HALean.Core HALean.Core.EventBus

/-- The deliveries in an output, in order: (job key, listener id, event). -/
def deliveries (out : Out) : List (Nat × String × Event) :=
  out.filterMap fun e => match e with
    | .delivery k l ev => some (k, l, ev)
    | _ => none

end HALean.Core.Hass

namespace HALean.Core.Hass
open HALean.Core HALean.Core.EventBus

/-- The output has no `unsupported` entry: the operation is not rejected. -/
def NoUnsup (out : Out) : Prop := ∀ e ∈ out, e.isUnsupported = false

end HALean.Core.Hass

namespace HALean.Core.Hass
open HALean.Core HALean.Core.EventBus

/-- The listeners of a snapshot that a dispatch delivers to: those whose
filter passes, except the opaque ones HA already had (`system`) and
`listen_once` listeners that already ran (`rm`, which grows as the dispatch
runs one). -/
def deliverable (data : Option Lean.Json) : List Nat → List Job → List Job
  | _, [] => []
  | rm, j :: js =>
    match filterPasses j data with
    | .ok true =>
      if j.system then deliverable data rm js
      else if j.once then
        if rm.contains j.key then deliverable data rm js
        else j :: deliverable data (j.key :: rm) js
      else j :: deliverable data rm js
    | _ => deliverable data rm js

end HALean.Core.Hass

namespace HALean.Core.Hass
open HALean.Core HALean.Core.EventBus

structure Keeps (h h' : Hass) : Prop where
  ready : h.ready <+: h'.ready
  main : h'.mainCont = h.mainCont

end HALean.Core.Hass

namespace HALean.Core.Hass
open HALean.Core HALean.Core.EventBus

/-- Parking the main task keeps its frames and queues its own step (`sleep(0)`) or adds it to the
future's waiters. -/
def ParkMainParks (pm : Hass → Wait → List Frame → Hass) : Prop :=
  ∀ (h : Hass) (w : Wait) (k : List Frame),
    (pm h w k).mainCont = k ∧
    (w = .soon → (pm h w k).ready = h.ready ++ [.step 0]) ∧
    (∀ f ws, w = .fut f → h.futOf f = .pending ws → (pm h w k).futOf f = .pending (ws ++ [0]))

end HALean.Core.Hass

namespace HALeanSpec
open Lean

/-- `attributes or {}` as `async_set` passes it on, written out. -/
def normAttrs (attrs : Option Json) : Json :=
  match attrs with
  | some a@(.obj _) => a
  | _ => Json.mkObj []

end HALeanSpec
