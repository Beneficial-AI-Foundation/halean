/-
  Specifications for `HALean/Helpers2/RateLimit.lean`, from what
  `KeyedRateLimit` documents and does:

    * a rate-limited call is deferred to `last_triggered + rate_limit`, only
      while that time is still in the future, and only one timer per key;
    * `async_triggered` cancels the key's timer and stamps the key;
    * `async_remove` leaves no timers.

  Float order is opaque to Lean, so statements about times are phrased with the
  same comparison the source makes (`≤` on the same sums), never by rewriting
  `now + (next - now)` to `next`, which does not hold for doubles.
-/
import CODE.HALean.Helpers2.RateLimit

namespace HALean.Helpers2
namespace KeyedRateLimit
variable {K : Type} [DecidableEq K]

/-! ### `async_cancel_timer`, `async_remove`, `async_has_timer` -/

theorem hasTimer_cancelTimer (s : KeyedRateLimit K) (key k : K) :
    (s.cancelTimer key).hasTimer k = (decide (k ≠ key) && s.hasTimer k) := by
  by_cases h : k = key <;> simp [hasTimer, cancelTimer, h]

theorem cancelTimer_lastTriggered (s : KeyedRateLimit K) (key : K) :
    (s.cancelTimer key).lastTriggered = s.lastTriggered := rfl

theorem cancelTimer_idem (s : KeyedRateLimit K) (key : K) :
    (s.cancelTimer key).cancelTimer key = s.cancelTimer key := by
  simp only [cancelTimer]; congr 1; funext k; by_cases h : k = key <;> simp [h]

theorem hasTimer_remove (s : KeyedRateLimit K) (k : K) : s.remove.hasTimer k = false := by
  simp [hasTimer, remove]

theorem remove_lastTriggered (s : KeyedRateLimit K) : s.remove.lastTriggered = s.lastTriggered := rfl

/-! ### `async_triggered` -/

theorem triggered_hasTimer (s : KeyedRateLimit K) (key : K) (now : Option Float) (clock : Float) :
    (s.triggered key now clock).hasTimer key = false := by
  simp [triggered, hasTimer, cancelTimer]

/-- Other keys keep their timers and their last-triggered times. -/
theorem triggered_other (s : KeyedRateLimit K) (key k : K) (now : Option Float) (clock : Float)
    (h : k ≠ key) :
    (s.triggered key now clock).timers k = s.timers k ∧
    (s.triggered key now clock).lastTriggered k = s.lastTriggered k := by
  simp [triggered, cancelTimer, h]

/-- The stamp is `now` when it is given and nonzero, else the clock. -/
theorem triggered_stamp_now (s : KeyedRateLimit K) (key : K) (n clock : Float) (h : (n == 0) = false) :
    (s.triggered key (some n) clock).lastTriggered key = some n := by
  simp [triggered, h]

theorem triggered_stamp_zero (s : KeyedRateLimit K) (key : K) (n clock : Float) (h : (n == 0) = true) :
    (s.triggered key (some n) clock).lastTriggered key = some clock := by
  simp [triggered, h]

theorem triggered_stamp_none (s : KeyedRateLimit K) (key : K) (clock : Float) :
    (s.triggered key none clock).lastTriggered key = some clock := by
  simp [triggered]

/-! ### `async_schedule_action` -/

/-- `rate_limit is None`: nothing happens. -/
theorem scheduleAction_noLimit (s : KeyedRateLimit K) (key : K) (now : Float) :
    (s.scheduleAction key none now).expiry = none ∧
    (s.scheduleAction key none now).armed = none ∧
    (s.scheduleAction key none now).state.timers = s.timers := by
  simp [scheduleAction]

/-- No last-triggered time for the key: not rate limited, timers untouched. -/
theorem scheduleAction_neverTriggered (s : KeyedRateLimit K) (key : K) (limit now : Float)
    (h : s.lastTriggered key = none) :
    (s.scheduleAction key (some limit) now).expiry = none ∧
    (s.scheduleAction key (some limit) now).armed = none ∧
    (s.scheduleAction key (some limit) now).state.timers = s.timers := by
  simp [scheduleAction, h]

/-- A stored `0.0` is falsy in `if not (last_triggered := ...)`: same outcome. -/
theorem scheduleAction_zeroStamp (s : KeyedRateLimit K) (key : K) (limit last now : Float)
    (hl : s.lastTriggered key = some last) (hz : (last == 0) = true) :
    (s.scheduleAction key (some limit) now).expiry = none ∧
    (s.scheduleAction key (some limit) now).armed = none ∧
    (s.scheduleAction key (some limit) now).state.timers = s.timers := by
  simp [scheduleAction, hl, hz]

/-- The window has passed (`next_call_time <= now`): the key's timer is
cancelled and `None` is returned. -/
theorem scheduleAction_expired (s : KeyedRateLimit K) (key : K) (limit last now : Float)
    (hl : s.lastTriggered key = some last) (hz : (last == 0) = false)
    (h : last + limit ≤ now) :
    (s.scheduleAction key (some limit) now).expiry = none ∧
    (s.scheduleAction key (some limit) now).armed = none ∧
    (s.scheduleAction key (some limit) now).state = s.cancelTimer key := by
  simp [scheduleAction, hl, hz, h]

/-- The window has not passed: the returned expiry is exactly
`last_triggered + rate_limit`, and it is strictly after `now`. -/
theorem scheduleAction_pending (s : KeyedRateLimit K) (key : K) (limit last now : Float)
    (hl : s.lastTriggered key = some last) (hz : (last == 0) = false)
    (h : ¬ last + limit ≤ now) :
    (s.scheduleAction key (some limit) now).expiry = some (last + limit) := by
  unfold scheduleAction
  simp only [hl, hz, h]
  cases s.timers key <;> simp [h]

/-- Soundness of the returned time: `expiry = some e` means a stored nonzero
`last_triggered` with `e = last_triggered + rate_limit` and `¬ e <= now`, so the
limiter never reports an expiry that is already due or earlier than its
window. -/
theorem scheduleAction_expiry_sound (s : KeyedRateLimit K) (key : K) (limit now e : Float)
    (h : (s.scheduleAction key (some limit) now).expiry = some e) :
    ∃ last, s.lastTriggered key = some last ∧ (last == 0) = false ∧
      e = last + limit ∧ ¬ e ≤ now := by
  unfold scheduleAction at h
  cases hl : s.lastTriggered key with
  | none => simp [hl] at h
  | some last =>
    simp only [hl] at h
    by_cases hz : (last == 0) = true
    · simp [hz] at h
    · have hz' : (last == 0) = false := by simpa using hz
      by_cases hle : last + limit ≤ now
      · simp [hz', hle] at h
      · cases ht : s.timers key <;> simp [hz', hle, ht] at h <;>
          exact ⟨last, rfl, hz', h.symm, by rw [← h]; exact hle⟩

/-- One timer at a time: with a timer already pending, a second hit arms
nothing and leaves the state as it was. -/
theorem scheduleAction_keepsTimer (s : KeyedRateLimit K) (key : K) (limit last now d : Float)
    (hl : s.lastTriggered key = some last) (hz : (last == 0) = false)
    (h : ¬ last + limit ≤ now) (ht : s.timers key = some d) :
    (s.scheduleAction key (some limit) now).armed = none ∧
    (s.scheduleAction key (some limit) now).state = s := by
  simp [scheduleAction, hl, hz, h, ht]

/-- No timer pending: one is armed with delay `next_call_time - now`, and the
key has a timer afterwards. -/
theorem scheduleAction_arms (s : KeyedRateLimit K) (key : K) (limit last now : Float)
    (hl : s.lastTriggered key = some last) (hz : (last == 0) = false)
    (h : ¬ last + limit ≤ now) (ht : s.timers key = none) :
    (s.scheduleAction key (some limit) now).armed = some (last + limit - now) ∧
    (s.scheduleAction key (some limit) now).state.hasTimer key = true := by
  simp [scheduleAction, hl, hz, h, ht, hasTimer]

/-- Scheduling never changes the recorded trigger times. -/
theorem scheduleAction_lastTriggered (s : KeyedRateLimit K) (key : K) (rl : Option Float) (now : Float) :
    (s.scheduleAction key rl now).state.lastTriggered = s.lastTriggered := by
  unfold scheduleAction
  cases rl with
  | none => rfl
  | some limit =>
    cases hl : s.lastTriggered key with
    | none => simp [hl]
    | some last =>
      simp only [hl]
      by_cases hz : (last == 0) = true
      · simp [hz]
      · by_cases hle : last + limit ≤ now
        · simp [hz, hle, cancelTimer]
        · simp only [hz, hle]; cases s.timers key <;> simp [hz, hle]

/-- Scheduling for one key never touches another key's timer. -/
theorem scheduleAction_otherTimers (s : KeyedRateLimit K) (key k : K) (rl : Option Float) (now : Float)
    (hk : k ≠ key) : (s.scheduleAction key rl now).state.timers k = s.timers k := by
  unfold scheduleAction
  cases rl with
  | none => rfl
  | some limit =>
    cases hl : s.lastTriggered key with
    | none => simp [hl]
    | some last =>
      simp only [hl]
      by_cases hz : (last == 0) = true
      · simp [hz]
      · by_cases hle : last + limit ≤ now
        · simp [hz, hle, cancelTimer, hk]
        · simp only [hz, hle]; cases s.timers key <;> simp [hz, hle, hk]

end KeyedRateLimit
end HALean.Helpers2
