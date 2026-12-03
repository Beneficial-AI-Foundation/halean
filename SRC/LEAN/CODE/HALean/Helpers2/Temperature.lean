/-
  `homeassistant/helpers/temperature.py::display_temp`, with the part of
  `util/unit_conversion.py::TemperatureConverter` it calls.

  Floating point: every operation here is a single IEEE double operation
  (`*`, `/`, `+`, `-`) that Python performs identically, so the conversion is
  bit-for-bit what CPython computes. `round(x)` and `round(x, 1)` are
  CPython's correctly rounded, half-to-even roundings (`pyRoundFloat`,
  `pyRound` from the template service, which work on the exact binary value;
  e.g. `round(2.675, 2) == 2.67`).

  The result type matters: `round(temperature)` is a Python `int`, while the
  `0.5` and `0.1` precisions give a `float`, so the two print differently
  (`21` against `21.0`). `Display` keeps that distinction.

  Omitted: `hass.config.units.temperature_unit` (passed in as `haUnit`), the
  `TemperatureConverter.converter_factory` `lru_cache` (no behaviour) and the
  `isinstance(temperature, Number)` / `TypeError` branch, which cannot arise
  from a `Float` argument (Python would also accept an `int` or a `bool`, or
  `Decimal`s that are `Number`s; those are not modelled).
  `util/unit_conversion.py` is not in the tracked upstream checkout, so
  its formulas below are translated from the installed `homeassistant`
  release (2026.10.4) and are not covered by `tools/drift.py`.
-/
import CODE.HALean.Template.Render

namespace HALean.Helpers2
open HALean.Template

/-- `UnitOfTemperature` values. -/
def CELSIUS : String := "°C"
def FAHRENHEIT : String := "°F"
def KELVIN : String := "K"

/-- `PRECISION_HALVES`, `PRECISION_TENTHS` -/
def PRECISION_HALVES : Float := 0.5
def PRECISION_TENTHS : Float := 0.1

/-- A Python number as `display_temp` returns it: `float` or `int`. -/
inductive Display where
  | float (f : Float)
  | int (i : Int)
  deriving Inhabited

/-- `TemperatureConverter._celsius_to_fahrenheit` etc. -/
def celsiusToFahrenheit (c : Float) : Float := c * 1.8 + 32.0
def celsiusToKelvin (c : Float) : Float := c + 273.15
def fahrenheitToCelsius (f : Float) : Float := (f - 32.0) / 1.8
def fahrenheitToKelvin (f : Float) : Float := 273.15 + ((f - 32.0) / 1.8)
def kelvinToCelsius (k : Float) : Float := k - 273.15
def kelvinToFahrenheit (k : Float) : Float := (k - 273.15) * 1.8 + 32.0

/-- `UNIT_NOT_RECOGNIZED_TEMPLATE.format(unit, "temperature")` raised as a
`HomeAssistantError`. -/
def unitNotRecognized (unit : String) : String :=
  s!"HomeAssistantError: {unit} is not a recognized temperature unit."

/-- `TemperatureConverter.converter_factory(from_unit, to_unit)(value)`,
applied at once. -/
def convertTemperature (fromUnit toUnit : String) (v : Float) : Except String Float :=
  if fromUnit == toUnit then pure v
  else if fromUnit == CELSIUS then
    if toUnit == FAHRENHEIT then pure (celsiusToFahrenheit v)
    else if toUnit == KELVIN then pure (celsiusToKelvin v)
    else throw (unitNotRecognized toUnit)
  else if fromUnit == FAHRENHEIT then
    if toUnit == CELSIUS then pure (fahrenheitToCelsius v)
    else if toUnit == KELVIN then pure (fahrenheitToKelvin v)
    else throw (unitNotRecognized toUnit)
  else if fromUnit == KELVIN then
    if toUnit == CELSIUS then pure (kelvinToCelsius v)
    else if toUnit == FAHRENHEIT then pure (kelvinToFahrenheit v)
    else throw (unitNotRecognized toUnit)
  else throw (unitNotRecognized fromUnit)

/-- Python's `round(x)` on a float: an `int`; `OverflowError` / `ValueError`
for infinity / NaN. -/
def pyRoundToInt (f : Float) : Except String Int :=
  if f.isNaN then throw "ValueError: cannot convert float NaN to integer"
  else if f.isInf then throw "OverflowError: cannot convert float infinity to integer"
  else pure (pyRoundFloat f)

/-- `display_temp(hass, temperature, unit, precision)`. `haUnit` is
`hass.config.units.temperature_unit`. -/
def displayTemp (haUnit : String) (temperature : Option Float) (unit : String)
    (precision : Float) : Except String (Option Display) := do
  let some t := temperature | return none
  -- If the temperature is not a number ... `TypeError` (not reachable for a Float)
  let t ← if unit != haUnit then convertTemperature unit haUnit t else pure t
  -- Round in the units appropriate
  if precision == PRECISION_HALVES then
    let q ← pyRoundToInt (t * 2)
    return some (.float (intToFloat q / 2.0))
  if precision == PRECISION_TENTHS then
    return some (.float (pyRound t 1))
  -- Integer as a fall back (PRECISION_WHOLE)
  return some (.int (← pyRoundToInt t))

end HALean.Helpers2
