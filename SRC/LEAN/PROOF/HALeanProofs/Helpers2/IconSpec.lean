/-
  Specifications for `HALean/Helpers2/Icon.lean`.

  Proved: `icon_for_signal_level` is determined exactly by its thresholds;
  `convert_shorthand_service_icon` wraps strings and fixes everything else;
  `icon_for_battery_level`'s branch structure (unknown, charging and low,
  discharging and low, discharging and full).

  Not provable on `Float`: that the rounded value in the two interior
  branches is the multiple of 20 (charging) or 10 (discharging) nearest to the
  level. Python computes `round(l / 20 - 0.01) * 20` in doubles, which Lean's
  kernel cannot evaluate. What it should equal is an exact integer formula
  (`l / 20 - 0.01 = (5 l - 1) / 100` can never be a half-integer, so no tie
  arises): `((5 l + 49) / 100) * 20`, resp. `((10 l + 49) / 100) * 10`. The
  `#guard` sweeps at the end check the compiled code against these formulas
  for every level from -1000 to 1000 (evidence, not a proof).
-/
import CODE.HALean.Helpers2.Icon

open Lean

namespace HALean.Helpers2

/-! ### `convert_shorthand_service_icon` -/

theorem convertShorthand_str (s : String) :
    convertShorthandServiceIcon (.str s) = Json.mkObj [("service", .str s)] := rfl

/-- A dict (or anything that is not a `str`) is returned as it is. -/
theorem convertShorthand_of_not_str (v : Json) (h : ∀ s, v ≠ .str s) :
    convertShorthandServiceIcon v = v := by
  cases v <;> simp_all [convertShorthandServiceIcon]

/-! ### `_load_icons_file` -/

/-- No `"services"` key: the icons come back untouched. -/
theorem iconsFilePostLoad_noServices (icons : Json) (e : String)
    (h : icons.getObjVal? "services" = .error e) : iconsFilePostLoad icons = .ok icons := by
  simp [iconsFilePostLoad, h, pure, Except.pure]

/-- A `services` that is not a dict fails at `.items()`. -/
theorem iconsFilePostLoad_badServices (icons v : Json)
    (h : icons.getObjVal? "services" = .ok v) (hv : ∀ o, v ≠ .obj o) :
    iconsFilePostLoad icons =
      .error s!"AttributeError: '{pyTypeName v}' object has no attribute 'items'" := by
  cases v <;> simp_all [iconsFilePostLoad, throw, throwThe, MonadExceptOf.throw]

/-! ### `icon_for_signal_level` -/

/-- Exactly Python's thresholds: `None` or `0` -> outline; `> 70` -> 3 bars;
`> 30` -> 2; everything else (including negative levels) -> 1. -/
theorem iconForSignalLevel_eq (l : Option Int) :
    iconForSignalLevel l =
      if l = none ∨ l = some 0 then "mdi:signal-cellular-outline"
      else if ∃ n, l = some n ∧ n > 70 then "mdi:signal-cellular-3"
      else if ∃ n, l = some n ∧ n > 30 then "mdi:signal-cellular-2"
      else "mdi:signal-cellular-1" := by
  cases l with
  | none => simp [iconForSignalLevel]
  | some n =>
    by_cases h0 : n = 0
    · simp [iconForSignalLevel, h0]
    · by_cases h1 : n > 70
      · simp [iconForSignalLevel, h0, h1]
      · by_cases h2 : n > 30
        · simp [iconForSignalLevel, h0, h1, h2]
        · simp [iconForSignalLevel, h0, h1, h2]

/-! ### `icon_for_battery_level` -/

theorem iconForBatteryLevel_none (c : Bool) :
    iconForBatteryLevel none c = .ok "mdi:battery-unknown" := by
  simp [iconForBatteryLevel, pure, Except.pure, bind, Except.bind]

/-- Charging at 10 % or less: the outline icon. -/
theorem iconForBatteryLevel_chargingLow (l : Int) (h : l ≤ 10) :
    iconForBatteryLevel (some l) true = .ok "mdi:battery-outline" := by
  have h1 : ¬ 10 < l := by omega
  simp [iconForBatteryLevel, h1, pure, Except.pure]

/-- Not charging at 5 % or less: the alert icon (also for negative levels). -/
theorem iconForBatteryLevel_alert (l : Int) (h : l ≤ 5) :
    iconForBatteryLevel (some l) false = .ok "mdi:battery-alert" := by
  simp [iconForBatteryLevel, h, pure, Except.pure, bind, Except.bind]

/-- Not charging at 95 % or more: the plain icon, with no suffix. -/
theorem iconForBatteryLevel_full (l : Int) (h : 95 ≤ l) :
    iconForBatteryLevel (some l) false = .ok "mdi:battery" := by
  have h1 : ¬ l ≤ 5 := by omega
  have h2 : ¬ l < 95 := by omega
  simp [iconForBatteryLevel, h1, h2, pure, Except.pure, bind, Except.bind]

/-! ### Examples and sweeps (checked by running the compiled code, not proofs) -/

private instance {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok x, .ok y => x == y
    | .error x, .error y => x == y
    | _, _ => false

#guard iconForBatteryLevel (some 100) true == .ok "mdi:battery-charging-100"
#guard iconForBatteryLevel (some 11) true == .ok "mdi:battery-charging-20"
#guard iconForBatteryLevel (some 50) false == .ok "mdi:battery-50"
#guard iconForBatteryLevel (some 5) false == .ok "mdi:battery-alert"
#guard iconForBatteryLevel (some 6) false == .ok "mdi:battery-10"
#guard iconForBatteryLevel (some 94) false == .ok "mdi:battery-90"
#guard iconForBatteryLevel (some 95) false == .ok "mdi:battery"
#guard iconForBatteryLevel (some 0) true == .ok "mdi:battery-outline"
#guard iconForBatteryLevel none true == .ok "mdi:battery-unknown"

/-- Python's `round(l / 20 - 0.01) * 20` as an exact integer formula. -/
private def chargingFormula (l : Int) : Int := ((5 * l + 49) / 100) * 20
private def dischargingFormula (l : Int) : Int := ((10 * l + 49) / 100) * 10

#guard (List.range 2001).all fun i =>
  let l : Int := (i : Int) - 1000
  (l ≤ 10 || iconForBatteryLevel (some l) true == .ok s!"mdi:battery-charging-{chargingFormula l}")
#guard (List.range 2001).all fun i =>
  let l : Int := (i : Int) - 1000
  (!(5 < l && l < 95) || iconForBatteryLevel (some l) false == .ok s!"mdi:battery-{dischargingFormula l}")

#guard iconForSignalLevel none == "mdi:signal-cellular-outline"
#guard iconForSignalLevel (some 71) == "mdi:signal-cellular-3"
#guard iconForSignalLevel (some 70) == "mdi:signal-cellular-2"
#guard iconForSignalLevel (some (-5)) == "mdi:signal-cellular-1"

-- the shorthand is expanded in place, everything else is left alone
#guard iconsFilePostLoad (Json.mkObj [("services", Json.mkObj [("a", .str "mdi:x"),
    ("b", Json.mkObj [("service", .str "mdi:y")])]), ("entity", .null)]) ==
  .ok (Json.mkObj [("services", Json.mkObj [("a", Json.mkObj [("service", .str "mdi:x")]),
    ("b", Json.mkObj [("service", .str "mdi:y")])]), ("entity", .null)])
#guard iconsFilePostLoad (Json.mkObj [("services", .str "x")]) ==
  .error "AttributeError: 'str' object has no attribute 'items'"

end HALean.Helpers2
