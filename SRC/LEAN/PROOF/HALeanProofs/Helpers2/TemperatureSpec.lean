/-
  Specifications for `HALean/Helpers2/Temperature.lean` (`display_temp`).

  What Python does, in the properties below:
    * `None` stays `None`;
    * a temperature in another unit goes through `TemperatureConverter`, which
      knows exactly the three units `°C`, `°F`, `K` and raises
      `HomeAssistantError` for any other;
    * the precision then picks the rounding: `0.5` -> `round(2t) / 2.0` (a
      float), `0.1` -> `round(t, 1)` (a float), anything else -> `round(t)`
      (an `int`), and rounding an infinity or NaN to an `int` raises.

  Not provable on `Float` (Lean keeps IEEE arithmetic opaque, and the kernel
  has no theory of it): round-trip bounds such as `|F(C(t)) - t| <= eps`, the
  `0.5`-grid property of the halves branch, and `|round(t) - t| <= 1/2`. The
  `#guard` examples at the end check concrete values by running the compiled
  code, against numbers worked out from Python's behaviour (not proofs).
-/
import CODE.HALean.Helpers2.Temperature

namespace HALean.Helpers2
open HALean.Template

/-! ### The converter -/

def validTempUnit (u : String) : Bool := u == CELSIUS || u == FAHRENHEIT || u == KELVIN

/-- Same unit: the identity (`lambda value: value`), whatever the unit is. -/
theorem convertTemperature_same (u : String) (v : Float) :
    convertTemperature u u v = .ok v := by
  simp [convertTemperature]; rfl

/-- Different units: a conversion exists exactly when both are temperature
units; otherwise the error names the first unit that is not recognized
(the target when the source is a known unit, else the source). -/
theorem convertTemperature_ok_iff (a b : String) (v : Float) (hne : (a == b) = false) :
    (∃ r, convertTemperature a b v = .ok r) ↔ (validTempUnit a = true ∧ validTempUnit b = true) := by
  unfold convertTemperature validTempUnit
  simp only [hne]
  by_cases h1 : a = CELSIUS <;> by_cases h2 : a = FAHRENHEIT <;> by_cases h3 : a = KELVIN <;>
    by_cases g1 : b = CELSIUS <;> by_cases g2 : b = FAHRENHEIT <;> by_cases g3 : b = KELVIN <;>
    simp_all [CELSIUS, FAHRENHEIT, KELVIN, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

theorem convertTemperature_unknownSource (a b : String) (v : Float) (ha : validTempUnit a = false)
    (hne : (a == b) = false) :
    convertTemperature a b v = .error (unitNotRecognized a) := by
  unfold validTempUnit at ha
  simp [CELSIUS, FAHRENHEIT, KELVIN] at ha
  obtain ⟨⟨h1, h2⟩, h3⟩ := ha
  simp [convertTemperature, hne, h1, h2, h3, CELSIUS, FAHRENHEIT, KELVIN, throw, throwThe,
    MonadExceptOf.throw]

/-! ### Rounding to an `int` -/

theorem pyRoundToInt_nan (f : Float) (h : f.isNaN = true) :
    pyRoundToInt f = .error "ValueError: cannot convert float NaN to integer" := by
  simp [pyRoundToInt, h, throw, throwThe, MonadExceptOf.throw]

theorem pyRoundToInt_inf (f : Float) (h : f.isNaN = false) (h2 : f.isInf = true) :
    pyRoundToInt f = .error "OverflowError: cannot convert float infinity to integer" := by
  simp [pyRoundToInt, h, h2, throw, throwThe, MonadExceptOf.throw]

theorem pyRoundToInt_finite (f : Float) (h : f.isNaN = false) (h2 : f.isInf = false) :
    pyRoundToInt f = .ok (pyRoundFloat f) := by
  simp [pyRoundToInt, h, h2, pure, Except.pure]

/-! ### `display_temp` -/

/-- `if temperature is None: return temperature` -/
theorem displayTemp_none (ha unit : String) (p : Float) :
    displayTemp ha none unit p = .ok none := rfl

/-- Same unit, a precision that is neither `0.5` nor `0.1`, and a finite
temperature: `round(temperature)`, an `int`. -/
theorem displayTemp_whole (ha : String) (t : Float) (p : Float)
    (hp1 : (p == PRECISION_HALVES) = false) (hp2 : (p == PRECISION_TENTHS) = false)
    (hn : t.isNaN = false) (hi : t.isInf = false) :
    displayTemp ha (some t) ha p = .ok (some (.int (pyRoundFloat t))) := by
  simp [displayTemp, hp1, hp2, hn, hi, pyRoundToInt, pure, Except.pure, bind, Except.bind]

/-- Same unit, precision `0.1`: `round(t, 1)`, a `float`; infinities and NaN
come back unchanged (Python's `round(x, n)` returns them as they are). -/
theorem displayTemp_tenths (ha : String) (t : Float) (p : Float)
    (hp1 : (p == PRECISION_HALVES) = false) (hp2 : (p == PRECISION_TENTHS) = true) :
    displayTemp ha (some t) ha p = .ok (some (.float (pyRound t 1))) := by
  simp [displayTemp, hp1, hp2, pure, Except.pure, bind, Except.bind]

/-- Same unit, precision `0.5`: always a `float` when it succeeds. -/
theorem displayTemp_halves_float (ha : String) (t : Float) (p : Float)
    (hp : (p == PRECISION_HALVES) = true) (r : Display)
    (h : displayTemp ha (some t) ha p = .ok (some r)) : ∃ f, r = .float f := by
  simp only [displayTemp, hp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
    bind, Except.bind] at h
  cases hq : pyRoundToInt (t * 2) with
  | error e => simp [hq] at h
  | ok q => simp [hq] at h; exact ⟨_, h.symm⟩

/-- The unit is converted first: converting from an unknown unit to the
display unit fails before any rounding. -/
theorem displayTemp_unknownUnit (ha unit : String) (t p : Float)
    (hu : validTempUnit unit = false) (hne : (unit == ha) = false) :
    displayTemp ha (some t) unit p = .error (unitNotRecognized unit) := by
  have h := convertTemperature_unknownSource unit ha t hu hne
  have hne' : (unit != ha) = true := by simp [bne, hne]
  simp [displayTemp, hne', h, bind, Except.bind]

/-! ### Examples (checked by running the compiled code, not proofs) -/

private def show? : Except String (Option Display) → String
  | .ok none => "None"
  | .ok (some (.float f)) => floatRepr f
  | .ok (some (.int i)) => toString i
  | .error e => e

-- round(21.5) == 22 and round(22.5) == 22 (ties to even); both are ints
#guard show? (displayTemp CELSIUS (some 21.5) CELSIUS 1) == "22"
#guard show? (displayTemp CELSIUS (some 22.5) CELSIUS 1) == "22"
#guard show? (displayTemp CELSIUS (some (-0.5)) CELSIUS 1) == "0"
-- round(2.675, 2) == 2.67 style: round(0.25, 1) == 0.2, round(0.35, 1) == 0.3
#guard show? (displayTemp CELSIUS (some 0.25) CELSIUS 0.1) == "0.2"
#guard show? (displayTemp CELSIUS (some 21.46) CELSIUS 0.1) == "21.5"
-- halves: round(21.26 * 2) / 2.0 == 21.5, round(21.2 * 2) / 2.0 == 21.0
#guard show? (displayTemp CELSIUS (some 21.26) CELSIUS 0.5) == "21.5"
#guard show? (displayTemp CELSIUS (some 21.2) CELSIUS 0.5) == "21.0"
-- 70 °F in °C is 21.11..., 100 °C is 212 °F, 0 K is -273.15 °C
#guard show? (displayTemp CELSIUS (some 70) FAHRENHEIT 0.1) == "21.1"
#guard show? (displayTemp FAHRENHEIT (some 100) CELSIUS 1) == "212"
#guard show? (displayTemp CELSIUS (some 0) KELVIN 0.1) == "-273.1"
#guard show? (displayTemp CELSIUS (some 21) "furlong" 1) ==
  "HomeAssistantError: furlong is not a recognized temperature unit."
#guard show? (displayTemp CELSIUS (some (0.0 / 0.0)) CELSIUS 1) ==
  "ValueError: cannot convert float NaN to integer"
#guard show? (displayTemp CELSIUS (some (1.0 / 0.0)) CELSIUS 0.5) ==
  "OverflowError: cannot convert float infinity to integer"
#guard show? (displayTemp CELSIUS none CELSIUS 1) == "None"

end HALean.Helpers2
