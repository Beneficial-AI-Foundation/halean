/-
  `homeassistant/helpers/icon.py`: the pure helpers.

    * `convert_shorthand_service_icon`
    * the transformation `_load_icons_file` applies to the parsed `icons.json`
      (`iconsFilePostLoad`; reading and parsing the file is I/O)
    * `icon_for_battery_level`, `icon_for_signal_level`

  `icon_for_battery_level` does `round(battery_level / 20 - 0.01) * 20`:
  `int / int` is CPython's correctly rounded true division (`ratToFloat`),
  `- 0.01` one IEEE subtraction, and `round(float)` is round-half-to-even to an
  `int` (`pyRoundFloat`). An integer so large that the division overflows
  raises `OverflowError`, as in Python. The `lru_cache` on the function has no
  behaviour.

  Differences that cannot be avoided: Lean's `Json` objects are ordered by key,
  where Python's dict keeps insertion order, so the key order of
  `iconsFilePostLoad`'s result is not that of the Python dict (the contents
  are equal).

  Omitted (not pure logic): `_load_icons_files`, `_async_get_component_icons`,
  `_IconsCache` (`asyncio.Lock`, executor jobs, the loader and
  `hass.data`), `async_get_icons`, and logging. They load files and cache
  across tasks.
-/
import CODE.HALean.Template.Value
import CODE.HALean.Template.DateParse
open Lean HALean.Template

namespace HALean.Helpers2

/-- `convert_shorthand_service_icon`: `str` -> `{"service": value}`, a dict is
returned as it is. -/
def convertShorthandServiceIcon : Json → Json
  | .str s => Json.mkObj [("service", .str s)]
  | v => v

/-- The Python type name an `AttributeError` message would give. -/
def pyTypeName : Json → String
  | .null => "NoneType"
  | .bool _ => "bool"
  | .num n => if n.exponent == 0 then "int" else "float"
  | .str _ => "str"
  | .arr _ => "list"
  | .obj _ => "dict"

/-- The part of `_load_icons_file` after `load_json_object`: if the icons have
`"services"`, every service's icon goes through
`convert_shorthand_service_icon`. A non-dict `services` raises
`AttributeError` at `.items()`. -/
def iconsFilePostLoad (icons : Json) : Except String Json :=
  match icons.getObjVal? "services" with
  | .error _ => pure icons
  | .ok (.obj services) =>
    pure (icons.setObjVal! "services"
      (Json.mkObj (services.toList.map fun (k, v) => (k, convertShorthandServiceIcon v))))
  | .ok other => throw s!"AttributeError: '{pyTypeName other}' object has no attribute 'items'"

/-- `icon_for_battery_level(battery_level, charging)`. -/
def iconForBatteryLevel (batteryLevel : Option Int := none) (charging : Bool := false) :
    Except String String := do
  let icon := "mdi:battery"
  let some lvl := batteryLevel | return icon ++ "-unknown"
  -- `round(battery_level / d - c) * d'` with `battery_level / d` an exact `int / int`
  let rnd (d : Nat) (c : Float) : Except String Int := do
    let q := ratToFloat (lvl < 0) lvl.natAbs d
    if q.isInf then throw "OverflowError: integer division result too large for a float"
    pure (pyRoundFloat (q - c))
  if charging && lvl > 10 then
    return icon ++ s!"-charging-{(← rnd 20 0.01) * 20}"
  else if charging then
    return icon ++ "-outline"
  else if lvl ≤ 5 then
    return icon ++ "-alert"
  else if 5 < lvl && lvl < 95 then
    return icon ++ s!"-{(← rnd 10 0.01) * 10}"
  return icon

/-- `icon_for_signal_level(signal_level)` -/
def iconForSignalLevel (signalLevel : Option Int := none) : String :=
  match signalLevel with
  | none => "mdi:signal-cellular-outline"
  | some l =>
    if l == 0 then "mdi:signal-cellular-outline"
    else if l > 70 then "mdi:signal-cellular-3"
    else if l > 30 then "mdi:signal-cellular-2"
    else "mdi:signal-cellular-1"

end HALean.Helpers2
