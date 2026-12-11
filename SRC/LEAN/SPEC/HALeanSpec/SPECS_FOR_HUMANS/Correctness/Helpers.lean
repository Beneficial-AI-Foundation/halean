/-
  Helpers

  The helper entities: input_boolean, input_number, input_select, counter, timer.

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
import SPEC.HALeanSpec.SECONDARY_SPECS.Helpers

namespace HALean.Helpers.InputBoolean
open HALean.Core HALean.Template


end HALean.Helpers.InputBoolean

namespace HALean.Helpers.InputNumber
open HALean.Core HALean.Template

/--PRIMARY SPEC
For a number helper (`input_number`): after a successful `set_value`, `increment` or `decrement`,
the value is not below the minimum and not above the maximum, and the settings are unchanged. A
`set_value` below the minimum or above the maximum is refused with an `Invalid` error. (A value
that is not a number, NaN, is neither below nor above, as in Home Assistant.) The three services
run exactly these functions: on success they write the new entity, on an error they leave the
entity unchanged, write nothing and raise the error to the caller; and a service call that
targets one helper entity (`helpers_call_bridge`) runs that service's handler on it.
-/
def _root_.HALeanSpec.input_number_stays_in_range : Prop :=
  (∀ {e e' : Entity} {v : Float} (h : setValue e v = .ok e'),
    e'.Bounded ∧ e'.cfg = e.cfg)
  ∧ (∀ {e e' : Entity} (h : increment e = .ok e'),
    e'.Bounded ∧ e'.cfg = e.cfg)
  ∧ (∀ {e e' : Entity} (h : decrement e = .ok e'),
    e'.Bounded ∧ e'.cfg = e.cfg)
  ∧ (∀ {e : Entity} {v : Float} (h : v < e.cfg.min ∨ v > e.cfg.max),
    ∃ err, setValue e v = .error err ∧ err.exception = "Invalid")
  ∧ (∀ (e : Entity) (args : List (String × Value)) (v : Float), lk args "value" = some (.float v) →
      (handle "set_value" args).exec e =
        match setValue e v with
        | .ok e' => (e', [.write e'.entityId e'.state e'.attrs false], none)
        | .error err => (e, [], some err))
  ∧ (∀ (e : Entity) (args : List (String × Value)),
      (handle "increment" args).exec e =
        match increment e with
        | .ok e' => (e', [.write e'.entityId e'.state e'.attrs false], none)
        | .error err => (e, [], some err))
  ∧ (∀ (e : Entity) (args : List (String × Value)),
      (handle "decrement" args).exec e =
        match decrement e with
        | .ok e' => (e', [.write e'.entityId e'.state e'.attrs false], none)
        | .error err => (e, [], some err))
  ∧ HALeanSpec.helpers_call_bridge

end HALean.Helpers.InputNumber

namespace HALean.Helpers.InputSelect
open HALean.Core HALean.Template

/--PRIMARY SPEC
For a selection helper (`input_select`): after a successful `select_option`,
`select_first`/`select_last` or `select_next`/`select_previous`, the current option is one of the
options, which are unchanged. After a successful `set_options` with a non-empty list, the current
option is one of the new options. Each service runs exactly the function of that name with the
validated arguments (`select_last` runs the selection of the last option, and so on): on success it
writes the new entity, on an error it leaves the entity unchanged and writes nothing; and a
service call that targets one helper entity (`helpers_call_bridge`) runs that service's handler
on it.
-/
def _root_.HALeanSpec.input_select_keeps_valid_option : Prop :=
  (∀ {e e' : Entity} {o : String} (h : selectOption e o = .ok e'),
    e'.Valid ∧ e'.options = e.options)
  ∧ (∀ {e e' : Entity} {i : Int} (h : selectIndex e i = .ok e'),
    e'.Valid ∧ e'.options = e.options)
  ∧ (∀ {e e' : Entity} {o : Int} {c : Bool} (h : offsetIndex e o c = .ok e'),
    e'.Valid ∧ e'.options = e.options)
  ∧ (∀ {e e' : Entity} {opts : List String} {w : Option String} (hne : opts ≠ []) (h : setOptions e opts = .ok (e', w)),
    e'.Valid ∧ e'.options = opts)
  ∧ (∀ (e : Entity) (args : List (String × Value)) (o : String), lkStr args "option" = some o →
      (handle "select_option" args).exec e = HALeanSpec.selectOutcome (selectOption e o) e)
  ∧ (∀ (e : Entity) (args : List (String × Value)),
      (handle "select_first" args).exec e = HALeanSpec.selectOutcome (selectIndex e 0) e)
  ∧ (∀ (e : Entity) (args : List (String × Value)),
      (handle "select_last" args).exec e = HALeanSpec.selectOutcome (selectIndex e (-1)) e)
  ∧ (∀ (e : Entity) (args : List (String × Value)) (c : Bool), lk args "cycle" = some (.bool c) →
      (handle "select_next" args).exec e = HALeanSpec.selectOutcome (offsetIndex e 1 c) e)
  ∧ (∀ (e : Entity) (args : List (String × Value)) (c : Bool), lk args "cycle" = some (.bool c) →
      (handle "select_previous" args).exec e = HALeanSpec.selectOutcome (offsetIndex e (-1) c) e)
  ∧ (∀ (e : Entity) (args : List (String × Value)),
      (handle "set_options" args).exec e =
        match setOptions e (strList (lk args "options")) with
        | .ok (e', w) => (e', (match w with | some m => [Effect.log "warning" m] | none => []) ++
                              [.write e'.entityId e'.state e'.attrs false], none)
        | .error err => (e, [], some err))
  ∧ HALeanSpec.helpers_call_bridge

end HALean.Helpers.InputSelect

namespace HALean.Helpers.InputSelect
open HALean.Core HALean.Template

-- Review 2: skipped (the review's added clauses, that config validation refuses an initial option
-- outside the options and that `Helpers.setup` only adds valid input_select entities, need the
-- result of the partial schema runner `Validator.run`, which the kernel cannot unfold; the review
-- itself leaves the setup clause as `sorry`, which is not allowed here).
/--PRIMARY SPEC
A selection helper created from settings with at least one option, and an initial option (if any)
among them, starts with its current option among the options, whether or not a previous state is
restored. Whenever the current option is among the options, the helper's state is that option
(so it is `unknown` only when an option is itself named `unknown`); it never falls back to
`unknown`.
-/
def _root_.HALeanSpec.input_select_create_valid : Prop :=
  (∀ (cfg : InputSelect.Config) (last : Option String) (hne : cfg.options ≠ []) (hi : ∀ i, cfg.initial = some i → i ∈ cfg.options),
    (InputSelect.Entity.create cfg last).Valid)
  ∧ (∀ {e : Entity} (h : e.Valid),
    e.state = e.current)

end HALean.Helpers.InputSelect

namespace HALean.Helpers.Counter
open HALean.Core HALean.Template

/--PRIMARY SPEC
For a counter helper whose minimum is not above its maximum: `increment`, `decrement` and `reset`
leave the value within the bounds that are set, and keep the counter's own settings (its minimum
and maximum). A successful `set_value` (whatever the bounds) stores exactly the requested value,
which is within the bounds, and leaves the settings unchanged. (A new counter may start outside
its bounds, as in Home Assistant.) The services run exactly these functions and write the result;
an error from `set_value` leaves the counter unchanged; and a service call that targets one helper
entity (`helpers_call_bridge`) runs that service's handler on it.
-/
def _root_.HALeanSpec.counter_stays_in_bounds : Prop :=
  (∀ (e : Entity) (hc : e.cfg.Consistent),
    (increment e).InBounds)
  ∧ (∀ (e : Entity) (hc : e.cfg.Consistent),
    (decrement e).InBounds)
  ∧ (∀ (e : Entity) (hc : e.cfg.Consistent),
    (reset e).InBounds)
  ∧ (∀ {e e' : Entity} {v : Int} (h : setValue e v = .ok e'),
    e'.InBounds ∧ e'.value = v ∧ e'.cfg = e.cfg)
  ∧ (∀ (e : Entity), (increment e).cfg = e.cfg ∧ (decrement e).cfg = e.cfg ∧ (reset e).cfg = e.cfg)
  ∧ (∀ (e : Entity) (args : List (String × Value)),
      (handle "increment" args).exec e = (increment e, [.write (increment e).entityId (increment e).state (increment e).attrs false], none))
  ∧ (∀ (e : Entity) (args : List (String × Value)),
      (handle "decrement" args).exec e = (decrement e, [.write (decrement e).entityId (decrement e).state (decrement e).attrs false], none))
  ∧ (∀ (e : Entity) (args : List (String × Value)),
      (handle "reset" args).exec e = (reset e, [.write (reset e).entityId (reset e).state (reset e).attrs false], none))
  ∧ (∀ (e : Entity) (args : List (String × Value)) (v : Int), lk args "value" = some (.int v) →
      (handle "set_value" args).exec e =
        match setValue e v with
        | .ok e' => (e', [.write e'.entityId e'.state e'.attrs false], none)
        | .error err => (e, [], some err))
  ∧ HALeanSpec.helpers_call_bridge

end HALean.Helpers.Counter

namespace HALean.Helpers.Timer
open HALean.Core HALean.Template

/--PRIMARY SPEC
Cancelling or finishing a timer that is running or paused leaves it idle, with nothing scheduled, no remaining time and no
end time, set back to its configured duration, and its callback is never due. This holds for the
`cancel` and `finish` services of a timer that is not idle (an idle timer is left as it is, with
no event and no write) and for the callback that runs when the timer ends (`_async_finished`), and
the timer's own settings do not change. The timer invariant (an idle timer is at rest, and a
scheduled callback belongs to an active timer with an end time) is established by creating a timer
and kept by every service and by the callback; a timer at rest never has its callback due. A
service call that targets one helper entity (`helpers_call_bridge`) runs that service's handler on
it.
-/
def _root_.HALeanSpec.timer_idle_after_cancel : Prop :=
  (∀ (e : Entity), HALeanSpec.TimerAtRest (toIdle e) ∧ (toIdle e).cfg = e.cfg)
  ∧ (∀ (e : Entity) (now : Int), (toIdle e).due now = false)
  ∧ (∀ (e : Entity) (args : List (String × Value)) (now : Int), e.state ≠ .idle →
      HALeanSpec.TimerAtRest ((handle "cancel" args now).exec e).1 ∧ ((handle "cancel" args now).exec e).1.cfg = e.cfg)
  ∧ (∀ (e : Entity) (args : List (String × Value)) (now : Int), e.state ≠ .idle →
      HALeanSpec.TimerAtRest ((handle "finish" args now).exec e).1 ∧ ((handle "finish" args now).exec e).1.cfg = e.cfg)
  ∧ (∀ (e : Entity) (args : List (String × Value)) (now : Int), e.state = .idle →
      (handle "cancel" args now).exec e = (e, [], none) ∧ (handle "finish" args now).exec e = (e, [], none))
  ∧ (∀ (e : Entity) (now : Int), HALeanSpec.TimerInv e → e.due now = true →
      HALeanSpec.TimerAtRest (finished.exec e).1 ∧ (finished.exec e).1.cfg = e.cfg)
  ∧ (∀ (e : Entity) (now : Int), HALeanSpec.TimerAtRest e → e.due now = false)
  ∧ (∀ (cfg : Config) last (e : Entity), Entity.create cfg last = some e → HALeanSpec.TimerInv e)
  ∧ (∀ (e : Entity) (service : String) (args : List (String × Value)) (now : Int),
      HALeanSpec.TimerInv e → HALeanSpec.TimerInv ((handle service args now).exec e).1)
  ∧ (∀ (e : Entity), HALeanSpec.TimerInv e → HALeanSpec.TimerInv (finished.exec e).1)
  ∧ HALeanSpec.helpers_call_bridge

end HALean.Helpers.Timer

namespace HALean.Helpers
open HALean.Core HALean.Template

/--PRIMARY SPEC
A helper service call changes only entities of the called domain (timers of other domains may
still finish on the clock tick that follows every call): in particular `entity_id: all` does not
reach entities of other domains.
-/
def _root_.HALeanSpec.helpers_call_stays_in_domain : Prop :=
  ∀ (h h' : Helpers) (d s : String) (data : List (String × Value)) (now : Int)
    (outs : List Out) (err : Option HALean.Helpers.PyErr),
    h.call d s data now = .ok h' outs err →
    ∀ (i : Nat) (x : Ent), h.entities[i]? = some x → x.domain ≠ d.toLower → x.domain ≠ Timer.DOMAIN →
      h'.entities[i]? = some x

/--PRIMARY SPEC
An in-range input_number `set_value` stores exactly the value; input_select `select_option`
selects the requested option and `select_first`/`select_last` the first/last one; away from its
bounds a counter's `increment`/`decrement` move by the step and `reset` restores `initial`, and a
`set_value` off the step is refused; input_boolean services keep the settings; without `initial`
an input_select keeps a restored option that is still valid.
-/
def _root_.HALeanSpec.helper_service_effects : Prop :=
  (∀ (e : InputNumber.Entity) (v : Float), ¬ (v < e.cfg.min) → ¬ (v > e.cfg.max) →
    InputNumber.setValue e v = .ok { e with value := v })
  ∧ (∀ (e : InputSelect.Entity) (o : String), o ∈ e.options →
    InputSelect.selectOption e o = .ok { e with current := o })
  ∧ (∀ (e : InputSelect.Entity) (x : String) (xs : List String), e.options = x :: xs →
    InputSelect.selectIndex e 0 = .ok { e with current := x })
  ∧ (∀ (e : InputSelect.Entity) (hne : e.options ≠ []),
    InputSelect.selectIndex e (-1) = .ok { e with current := e.options.getLast hne })
  ∧ (∀ (e : Counter.Entity), (∀ M, e.cfg.maximum = some M → e.value + e.cfg.step ≤ M) →
      (∀ m, e.cfg.minimum = some m → m ≤ e.value + e.cfg.step) →
      (Counter.increment e).value = e.value + e.cfg.step)
  ∧ (∀ (e : Counter.Entity), (∀ M, e.cfg.maximum = some M → e.value - e.cfg.step ≤ M) →
      (∀ m, e.cfg.minimum = some m → m ≤ e.value - e.cfg.step) →
      (Counter.decrement e).value = e.value - e.cfg.step)
  ∧ (∀ (e : Counter.Entity), (∀ M, e.cfg.maximum = some M → e.cfg.initial ≤ M) →
      (∀ m, e.cfg.minimum = some m → m ≤ e.cfg.initial) →
      (Counter.reset e).value = e.cfg.initial)
  ∧ (∀ (e : Counter.Entity) (v : Int), v % e.cfg.step ≠ 0 → ∃ err, Counter.setValue e v = .error err)
  ∧ (∀ (e : InputBoolean.Entity), (InputBoolean.turnOn e).cfg = e.cfg ∧
      (InputBoolean.turnOff e).cfg = e.cfg ∧ (InputBoolean.toggle e).cfg = e.cfg)
  ∧ (∀ (cfg : InputSelect.Config) (s : String), cfg.initial = none → s ∈ cfg.options →
      (InputSelect.Entity.create cfg (some s)).current = s)

end HALean.Helpers
