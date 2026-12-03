/-
  `homeassistant/helpers/ratelimit.py::KeyedRateLimit`: the scheduling
  decisions, as a pure state transition.

  The upstream object holds two dicts: `_last_triggered` (key -> float) and
  `_rate_limit_timers` (key -> `asyncio.TimerHandle`). Here both are partial
  maps from keys (any type with decidable equality, standing in for
  `Hashable`). A timer is represented by the delay it was armed with (the
  `next_call_time - now` handed to `loop.call_later`); what the timer does when
  it fires (calling `action(*args)`), and `handle.cancel()`, are effects and
  are not modelled: cancelling a timer is removing it from the map.

  Omitted (not pure logic): `hass`, `hass.loop.call_later` and running the
  action, `TimerHandle.cancel`, `time.time()` (passed in as `clock`), and the
  `_LOGGER.debug` call.
-/
namespace HALean.Helpers2

/-- `KeyedRateLimit`'s two dicts. -/
structure KeyedRateLimit (K : Type) where
  /-- `_last_triggered` -/
  lastTriggered : K → Option Float := fun _ => none
  /-- `_rate_limit_timers`: the delay of the pending `call_later`. -/
  timers : K → Option Float := fun _ => none

/-- What `async_schedule_action` hands back, plus the timer it armed. -/
structure ScheduleResult (K : Type) where
  state : KeyedRateLimit K
  /-- The return value: the time the rate limit will expire, if it is hit. -/
  expiry : Option Float
  /-- `some delay` when a `call_later(delay, action, *args)` was made. -/
  armed : Option Float

namespace KeyedRateLimit
variable {K : Type} [DecidableEq K]

/-- `async_has_timer`: `key in self._rate_limit_timers` -/
def hasTimer (s : KeyedRateLimit K) (key : K) : Bool := (s.timers key).isSome

/-- `async_cancel_timer`: `self._rate_limit_timers.pop(key, None)` (and cancel). -/
def cancelTimer (s : KeyedRateLimit K) (key : K) : KeyedRateLimit K :=
  { s with timers := fun k => if k = key then none else s.timers k }

/-- `async_triggered(key, now)`: cancel the timer, then
`self._last_triggered[key] = now or time.time()`. `now or x` takes `x` when
`now` is `None` or `0.0` (also `-0.0`); a NaN is truthy. `clock` is the value
`time.time()` would return. -/
def triggered (s : KeyedRateLimit K) (key : K) (now : Option Float) (clock : Float) :
    KeyedRateLimit K :=
  let s := s.cancelTimer key
  let t := match now with
    | some n => if n == 0 then clock else n
    | none => clock
  { s with lastTriggered := fun k => if k = key then some t else s.lastTriggered k }

/-- `async_remove`: cancel every timer and clear the dict. -/
def remove (s : KeyedRateLimit K) : KeyedRateLimit K :=
  { s with timers := fun _ => none }

/-- `async_schedule_action(key, rate_limit, now, action, *args)`. -/
def scheduleAction (s : KeyedRateLimit K) (key : K) (rateLimit : Option Float) (now : Float) :
    ScheduleResult K :=
  match rateLimit with
  | none => { state := s, expiry := none, armed := none }
  | some limit =>
    match s.lastTriggered key with
    | none => { state := s, expiry := none, armed := none }
    | some last =>
      -- `not (last_triggered := ...)`: a stored 0.0 is as good as no entry
      if last == 0 then { state := s, expiry := none, armed := none } else
      let nextCallTime := last + limit
      if nextCallTime ≤ now then
        { state := s.cancelTimer key, expiry := none, armed := none }
      else
        match s.timers key with
        | some _ => { state := s, expiry := some nextCallTime, armed := none }
        | none =>
          { state := { s with timers := fun k => if k = key then some (nextCallTime - now) else s.timers k },
            expiry := some nextCallTime, armed := some (nextCallTime - now) }

end KeyedRateLimit
end HALean.Helpers2
