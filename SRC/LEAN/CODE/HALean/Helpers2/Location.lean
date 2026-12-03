/-
  `homeassistant/helpers/location.py`: `get_state_coordinates`, `has_location`,
  `closest`, `find_coordinates`, `resolve_zone`, `_get_location_from_attributes`.

  They run on the state machine model of `HALean/Core` (`StateMachine`,
  `State`), so `hass.states.get` is `StateMachine.get` (the id as given, then
  lower-cased) and `hass.states.async_all("zone")` is
  `StateMachine.asyncAll (.one "zone")`.

  Distances come from the existing translation of `util/location.py`
  (`HALean.Automation.distance`, Vincenty's formula in IEEE doubles with the
  platform's libm, as the sun/zone code already documents). So `closest`
  agrees with Python wherever `distance` does, and no further.

  Float-valued attributes are read as Python reads them: a JSON integer is an
  `int` (converted with CPython's correctly rounded `float(int)` where it is
  used in arithmetic), a JSON float is a `float`, a JSON `true`/`false` is an
  `int` (`bool` is a subclass of `int`, so `isinstance(True, (float, int))`).
  `_get_location_from_attributes` formats with `str()` (an f-string), so a
  float attribute prints as Python's shortest round-trip `repr`
  (`floatRepr`), an int as an int, a missing attribute as `None`.

  `find_coordinates` recurses along entity states. Python's termination
  argument is the `recursion_history` list: a call only recurses on a name not
  in the history and adds it, and each name is an existing entity id. Lean
  needs a decreasing argument, so the recursion carries a fuel of
  `states.length + 2` steps, which is more than any chain of distinct existing
  entity ids can use; running out of fuel (unreachable) returns `None`. That
  the fuel is enough is argued here, not proved.

  Omitted: `_LOGGER` calls (debug/error logging), `isinstance(state, State)`
  in `has_location` (always true for a `State` argument), and the `Coordinates`
  `NamedTuple` (a `Float × Float`).
-/
import CODE.HALean.Core.StateMachine
import CODE.HALean.Automation.Location
import CODE.HALean.Template.DateParse
open Lean HALean.Template HALean.Core

namespace HALean.Helpers2

/-- `isinstance(x, (float, int))` and the value as a Python number, as a float. -/
def pyNumberAttr (j : Json) : Option Float :=
  match Value.ofJson j with
  | .int i => some (intToFloat i)
  | .float f => some f
  | .bool b => some (if b then 1 else 0)
  | _ => none

/-- `get_state_coordinates`: the `(latitude, longitude)` pair when both
attributes are numbers. -/
def getStateCoordinates (s : State) : Option (Float × Float) :=
  match s.attributes.getObjVal? "latitude" with
  | .ok lat =>
    match pyNumberAttr lat with
    | some la =>
      match s.attributes.getObjVal? "longitude" with
      | .ok lon =>
        match pyNumberAttr lon with
        | some lo => some (la, lo)
        | none => none
      | .error _ => none
    | none => none
  | .error _ => none

/-- `has_location` -/
def hasLocation (s : State) : Bool := (getStateCoordinates s).isSome

/-- Python's `min(items, key=key)`: the first item whose key no later key is
strictly below (`lt` is `<` on keys). -/
def pyMinBy {α β : Type} (lt : β → β → Bool) (key : α → β) : List α → Option α
  | [] => none
  | x :: xs => some (xs.foldl (fun b y => if lt (key y) (key b) then y else b) x)

/-- The sort key of `closest`: `distance(lat_s, lon_s, latitude, longitude) or 0`. -/
def closestKey (latitude longitude : Float) (s : State) : Float :=
  match getStateCoordinates s with
  | none => 0  -- not reached: only states with a location are keyed
  | some (la, lo) =>
    match HALean.Automation.distance la lo latitude longitude with
    | none => 0
    | some d => if d == 0 then 0 else d

/-- `closest(latitude, longitude, states)` -/
def closest (latitude longitude : Float) (states : List State) : Option State :=
  let withLocation := states.filter hasLocation
  pyMinBy (fun a b => a < b) (closestKey latitude longitude) withLocation

/-- An `SMError` the state machine raised, as text. -/
def smErrStr (e : SMError) : String := toString (repr e)

/-- `hass.states.get(name)` -/
def statesGet (sm : StateMachine) (name : String) : Except String (Option State) :=
  match sm.get name with
  | .ok r => pure r
  | .error e => throw (smErrStr e)

/-- `_get_location_from_attributes`: `f"{lat},{lon}"` with `str()` of the raw
attribute values (`None` when missing). -/
def locationFromAttributes (s : State) : Except String String := do
  let str (k : String) : Except String String :=
    match s.attributes.getObjVal? k with
    | .ok v => pyStr (Value.ofJson v)
    | .error _ => pure "None"
  let la ← str "latitude"
  let lo ← str "longitude"
  pure (la ++ "," ++ lo)

/-- `resolve_zone(hass, zone_name)`: the first zone whose friendly name is
`zone_name`. -/
def resolveZone (sm : StateMachine) (zoneName : String) : Except String (Option String) :=
  match sm.asyncAll (.one "zone") with
  | .error e => throw (smErrStr e)
  | .ok states =>
    match states.find? (fun s => s.name == .str zoneName) with
    | some s => do pure (some (← locationFromAttributes s))
    | none => pure none

/-- `find_coordinates`, with `recursion_history` as a list (`None` is `[]`
after the `if recursion_history is None` line) and a fuel (see the header). -/
def findCoordinatesAux (sm : StateMachine) : Nat → String → List String →
    Except String (Option String)
  | 0, _, _ => pure none
  | fuel + 1, name, history => do
    -- Check if a friendly name of a zone was supplied
    if let some zoneCoords ← resolveZone sm name then return some zoneCoords
    -- Check if an entity_id was supplied.
    let some entityState ← statesGet sm name | return some name
    -- Check if the entity_state has location attributes
    if hasLocation entityState then return some (← locationFromAttributes entityState)
    -- Check if entity_state is a zone
    if let some zoneEntity ← statesGet sm s!"zone.{entityState.state}" then
      if hasLocation zoneEntity then return some (← locationFromAttributes zoneEntity)
    -- Check if entity_state is a friendly name of a zone
    if let some zoneCoords ← resolveZone sm entityState.state then return some zoneCoords
    -- Check if entity_state is an entity_id
    let history := history ++ [name]
    if history.contains entityState.state then return none
    if let some _ ← statesGet sm entityState.state then
      return (← findCoordinatesAux sm fuel entityState.state history)
    -- Might be an address, coordinates or anything else.
    return some entityState.state

/-- `find_coordinates(hass, name, recursion_history)` -/
def findCoordinates (sm : StateMachine) (name : String) (recursionHistory : Option (List String) := none) :
    Except String (Option String) :=
  findCoordinatesAux sm (sm.states.length + 2) name (recursionHistory.getD [])

end HALean.Helpers2
