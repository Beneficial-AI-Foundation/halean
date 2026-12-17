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

namespace HALean.Helpers.InputNumber
open HALean.Core HALean.Template

/--PRIMARY SPEC
For a number helper (`input_number`): after a successful `set_value`, `increment` or `decrement`,
the value is not below the minimum and not above the maximum, and the settings are unchanged. A
`set_value` below the minimum or above the maximum is refused with an `Invalid` error. (A value that
is not a number, NaN, is neither below nor above, as in Home Assistant.) The three services run
exactly these functions, with the arguments the service schema has validated (a `value` is always a
number): on success they write the new entity, on an error they leave the entity unchanged, write
nothing and raise the error to the caller; and a service call whose `entity_id` names one entity of
the called domain and that names no device, area, floor or label (HALean refuses those targets as
unsupported), once the schema has accepted its data (`helpers_call_bridge`), runs that service's
handler on it.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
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
writes the new entity, on an error it leaves the entity unchanged and writes nothing; and a service
call whose `entity_id` names one entity of the called domain and that names no device, area, floor
or label (HALean refuses those targets as unsupported), once the schema has accepted its data
(`helpers_call_bridge`), runs that service's handler on it.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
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

/--PRIMARY SPEC
A selection helper created from settings with at least one option, and an initial option (if any)
among them, starts with its current option among the options, whether or not a previous state is
restored. Config validation, once the schema has accepted the settings, refuses an initial option
that is not among the options and accepts the settings otherwise, so every accepted configuration
meets the second condition. (That the schema refuses an empty option list,
and that setup creates each helper this way, are tested, not proved.) Whenever the current option is
among the options, the helper's state is that option (so it is `unknown` only when an option is
itself named `unknown`); it never falls back to `unknown`.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.input_select_create_valid : Prop :=
  (((∀ (cfg : InputSelect.Config) (last : Option String) (hne : cfg.options ≠ []) (hi : ∀ i, cfg.initial = some i → i ∈ cfg.options),
     (InputSelect.Entity.create cfg last).Valid)
   ∧ (∀ {e : Entity} (h : e.Valid),
     e.state = e.current))
  -- config validation: an accepted `initial` is one of the (de-duplicated) options
  ∧ (∀ (id : String) (v : Value) (cfg : InputSelect.Config) (w : Option String),
      InputSelect.decode id v = .ok (cfg, w) → ∀ i, cfg.initial = some i → i ∈ cfg.options))
  -- config validation refuses an initial option outside the options, and accepts the rest
  ∧ (∀ (id : String) (v : Value) (kvs : List (String × Value)), runDict InputSelect.fields v = .ok kvs →
      ((∃ r, InputSelect.decode id v = .ok r) ↔ ∀ i, lkStr kvs "initial" = some i → i ∈ strList (lk kvs "options")))

/--PRIMARY SPEC
An input_select whose settings give an initial option starts on that option, whether or not a
previous state is restored.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.input_select_starts_at_initial : Prop :=
  ∀ (cfg : Config) (last : Option String) (i : String), cfg.initial = some i → (Entity.create cfg last).current = i

end HALean.Helpers.InputSelect

namespace HALean.Helpers.Counter
open HALean.Core HALean.Template

/--PRIMARY SPEC
For a counter helper whose minimum is not above its maximum: `increment`, `decrement` and `reset`
leave the value within the bounds that are set, and keep the counter's own settings (its minimum and
maximum). A successful `set_value` (whatever the bounds) stores exactly the requested value, which
is within the bounds, and leaves the settings unchanged. (A new counter may start outside its
bounds, as in Home Assistant.) The services run exactly these functions, with the arguments the
service schema has validated (a `value` is always a whole number), and write the result; an error
from `set_value` leaves the counter unchanged; and a service call whose `entity_id` names one entity
of the called domain and that names no device, area, floor or label (HALean refuses those targets as
unsupported), once the schema has accepted its data (`helpers_call_bridge`), runs that service's
handler on it.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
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
Cancelling or finishing a timer that is running or paused leaves it idle, with nothing scheduled, no
remaining time and no end time, set back to its configured duration, and its callback is never due.
This holds for the `cancel` and `finish` services of a timer that is not idle (an idle timer is left
as it is, with no event and no write) and for the callback that runs when the timer ends
(`_async_finished`), and the timer's own settings do not change. The timer invariant (an idle timer
is at rest, and a scheduled callback belongs to an active timer with an end time) is established by
creating a timer and kept by every service and by the callback; a timer at rest never has its
callback due. A service call whose `entity_id` names one entity of the called domain and that names
no device, area, floor or label (HALean refuses those targets as unsupported), once the schema has
accepted its data (`helpers_call_bridge`), runs that service's handler on it.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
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
A helper service call leaves every entity of another domain unchanged, with one exception: a timer
of another domain that is due finishes, exactly as its scheduled callback finishes it (a call to a
service of a domain that is set up, that passes validation and that HALean does not report as
unsupported, ends with a clock tick, and on that call such a timer does finish). In particular
`entity_id: all` does not reach entities of other domains.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.helpers_call_stays_in_domain : Prop :=
  (∀ (h h' : Helpers) (d s : String) (data : List (String × Value)) (now : Int)
    (outs : List Out) (err : Option HALean.Helpers.PyErr),
    h.call d s data now = .ok h' outs err →
    ∀ (i : Nat) (x : Ent), h.entities[i]? = some x → x.domain ≠ d.toLower →
      h'.entities[i]? = some x ∨
      ∃ t, x = .timer t ∧ t.due now = true ∧ h'.entities[i]? = some (.timer (Timer.finished.exec t).1))
  -- on a validated call that is not reported as unsupported, a due timer of another domain finishes
  ∧ (∀ (h h' : Helpers) (d s n : String) (data : List (String × Value)) (now : Int)
    (fields : List Field) (validated : List (String × Value)) (outs : List Out)
    (err : Option HALean.Helpers.PyErr) (i : Nat) (t : Timer.Entity),
    h.loaded.contains d.toLower = true →
    (servicesOf d.toLower).find? (·.1 == s.toLower) = some (n, fields) →
    validateEntityCall fields data = .ok validated →
    h.call d s data now = .ok h' outs err →
    h.entities[i]? = some (.timer t) → Timer.DOMAIN ≠ d.toLower → t.due now = true →
    h'.entities[i]? = some (.timer (Timer.finished.exec t).1))

/--PRIMARY SPEC
An in-range input_number `set_value` stores exactly the value; input_select `select_option` selects
the requested option when it is one of the options, and `select_first`/`select_last` select the
first/last of the (non-empty) options; when the new value fits every bound that is set, a counter's
`increment`/`decrement` move by the step, and `reset` restores `initial` when `initial` fits them; a
counter `set_value` that is not a multiple of the step is refused; input_boolean services keep the
settings; without `initial` an input_select keeps a restored option that is still valid (this clause
is about creating the entity, `Entity.create`). Each of these services runs exactly that function,
with the arguments the service schema has validated (a `value` is a number for input_number and a
whole number for counter, an `option` is text), and writes the result when it succeeds and nothing
when it fails; and a service call whose `entity_id` names one entity of the called domain and that
names no device, area, floor or label (HALean refuses those targets as unsupported), once the schema
has accepted its data (`helpers_call_bridge`), runs that service's handler on it.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.helper_service_effects : Prop :=
  ((∀ (e : InputNumber.Entity) (v : Float), ¬ (v < e.cfg.min) → ¬ (v > e.cfg.max) →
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
       (InputSelect.Entity.create cfg (some s)).current = s))
  -- a call that names one entity of the called domain runs that service's handler on it
  ∧ HALeanSpec.helpers_call_bridge
  -- the input_boolean services run `turnOn`/`turnOff`/`toggle` and write the state
  ∧ (∀ (e : InputBoolean.Entity) (args : List (String × Value)),
      (InputBoolean.handle "turn_on" args).exec e =
        (InputBoolean.turnOn e, [.write (InputBoolean.turnOn e).entityId (InputBoolean.turnOn e).state (InputBoolean.turnOn e).attrs false], none))
  ∧ (∀ (e : InputBoolean.Entity) (args : List (String × Value)),
      (InputBoolean.handle "turn_off" args).exec e =
        (InputBoolean.turnOff e, [.write (InputBoolean.turnOff e).entityId (InputBoolean.turnOff e).state (InputBoolean.turnOff e).attrs false], none))
  ∧ (∀ (e : InputBoolean.Entity) (args : List (String × Value)),
      (InputBoolean.handle "toggle" args).exec e =
        (InputBoolean.toggle e, [.write (InputBoolean.toggle e).entityId (InputBoolean.toggle e).state (InputBoolean.toggle e).attrs false], none))
  -- input_number `set_value`, input_select `select_option`/`select_first`/`select_last`
  ∧ (∀ (e : InputNumber.Entity) (args : List (String × Value)) (v : Float), lk args "value" = some (.float v) →
      (InputNumber.handle "set_value" args).exec e =
        match InputNumber.setValue e v with
        | .ok e' => (e', [.write e'.entityId e'.state e'.attrs false], none)
        | .error err => (e, [], some err))
  ∧ (∀ (e : InputSelect.Entity) (args : List (String × Value)) (o : String), lkStr args "option" = some o →
      (InputSelect.handle "select_option" args).exec e = HALeanSpec.selectOutcome (InputSelect.selectOption e o) e)
  ∧ (∀ (e : InputSelect.Entity) (args : List (String × Value)),
      (InputSelect.handle "select_first" args).exec e = HALeanSpec.selectOutcome (InputSelect.selectIndex e 0) e)
  ∧ (∀ (e : InputSelect.Entity) (args : List (String × Value)),
      (InputSelect.handle "select_last" args).exec e = HALeanSpec.selectOutcome (InputSelect.selectIndex e (-1)) e)
  -- counter `increment`/`decrement`/`reset`/`set_value`
  ∧ (∀ (e : Counter.Entity) (args : List (String × Value)),
      (Counter.handle "increment" args).exec e =
        (Counter.increment e, [.write (Counter.increment e).entityId (Counter.increment e).state (Counter.increment e).attrs false], none))
  ∧ (∀ (e : Counter.Entity) (args : List (String × Value)),
      (Counter.handle "decrement" args).exec e =
        (Counter.decrement e, [.write (Counter.decrement e).entityId (Counter.decrement e).state (Counter.decrement e).attrs false], none))
  ∧ (∀ (e : Counter.Entity) (args : List (String × Value)),
      (Counter.handle "reset" args).exec e =
        (Counter.reset e, [.write (Counter.reset e).entityId (Counter.reset e).state (Counter.reset e).attrs false], none))
  ∧ (∀ (e : Counter.Entity) (args : List (String × Value)) (v : Int), lk args "value" = some (.int v) →
      (Counter.handle "set_value" args).exec e =
        match Counter.setValue e v with
        | .ok e' => (e', [.write e'.entityId e'.state e'.attrs false], none)
        | .error err => (e, [], some err))

end HALean.Helpers

namespace HALean.Helpers.InputBoolean
open HALean.Core HALean.Template

/--PRIMARY SPEC
For an on/off helper (`input_boolean`): toggling twice gives back the same helper, and toggling
always changes its state; turning it on (or off) twice is the same as once, and afterwards its
state is `on` (or `off`). The `toggle`, `turn_on` and `turn_off` services run exactly these
functions and write the new state, and a service call whose `entity_id` names one entity of the
called domain and that names no device, area, floor or label (HALean refuses those targets as
unsupported), once the schema has accepted its data (`helpers_call_bridge`), runs that service's
handler on it.
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.input_boolean_services : Prop :=
  (∀ (e : Entity),
    toggle (toggle e) = e)
  ∧ (∀ (e : Entity),
    (toggle e).state ≠ e.state)
  ∧ (∀ (e : Entity),
    turnOn (turnOn e) = turnOn e)
  ∧ (∀ (e : Entity),
    turnOff (turnOff e) = turnOff e)
  ∧ (∀ (e : Entity),
    (turnOn e).state = "on")
  ∧ (∀ (e : Entity),
    (turnOff e).state = "off")
  ∧ (∀ (e : Entity) (args : List (String × Value)),
      (handle "toggle" args).exec e = (toggle e, [.write (toggle e).entityId (toggle e).state (toggle e).attrs false], none))
  ∧ (∀ (e : Entity) (args : List (String × Value)),
      (handle "turn_on" args).exec e = (turnOn e, [.write (turnOn e).entityId (turnOn e).state (turnOn e).attrs false], none))
  ∧ (∀ (e : Entity) (args : List (String × Value)),
      (handle "turn_off" args).exec e = (turnOff e, [.write (turnOff e).entityId (turnOff e).state (turnOff e).attrs false], none))
  ∧ HALeanSpec.helpers_call_bridge

end HALean.Helpers.InputBoolean

namespace HALean.Helpers
open HALean.Core HALean.Template

/--PRIMARY SPEC
When a helper service is called with `entity_id: all`, the entities it runs on are only the ones
of the called domain: no index it selects holds the empty id, which stands for an entity of another
domain. Such a call (`Helpers.call`), once the schema has accepted its data, leaves every entity it
does not select unchanged, except that a timer that is due may finish, exactly as its scheduled
callback finishes it. (That the call runs the handler on each entity it selects, once, is tested,
not proved.)
The shipped programs `halean-automation` and `halean-script` do not contain or run this code.
-/
def _root_.HALeanSpec.selectTargets_all_in_domain : Prop :=
  (∀ (ids : List String) (i : Nat), i ∈ selectTargets ids .all → ids[i]? ≠ some "")
  -- at `Helpers.call`: a validated `entity_id: all` call does not touch an entity it does not select
  ∧ (∀ (h h' : Helpers) (d s n : String) (data : List (String × Value)) (now : Int)
    (fields : List Field) (validated : List (String × Value)) (outs : List Out)
    (err : Option HALean.Helpers.PyErr),
    (servicesOf d.toLower).find? (·.1 == s.toLower) = some (n, fields) →
    validateEntityCall fields data = .ok validated →
    targetOf validated = .ok .all →
    h.call d s data now = .ok h' outs err →
    ∀ (i : Nat) (x : Ent), h.entities[i]? = some x →
      i ∉ selectTargets (h.entities.map fun e => if e.domain == d.toLower then e.entityId else "") .all →
      h'.entities[i]? = some x ∨
        ∃ t, x = .timer t ∧ t.due now = true ∧ h'.entities[i]? = some (.timer (Timer.finished.exec t).1))

end HALean.Helpers
