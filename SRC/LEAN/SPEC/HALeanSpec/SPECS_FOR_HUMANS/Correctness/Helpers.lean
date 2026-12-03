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

namespace HALean.Helpers.InputBoolean
open HALean.Core HALean.Template

/--PRIMARY SPEC
For an on/off helper (`input_boolean`): toggling twice gives back the same helper, and toggling
always changes its state; turning it on (or off) twice is the same as once, and afterwards its
state is `on` (or `off`).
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

end HALean.Helpers.InputBoolean

namespace HALean.Helpers.InputNumber
open HALean.Core HALean.Template

/--PRIMARY SPEC
For a number helper (`input_number`): after a successful `set_value`, `increment` or `decrement`,
the value is not below the minimum and not above the maximum, and the settings are unchanged. A
`set_value` below the minimum or above the maximum is refused with an `Invalid` error. (A value
that is not a number, NaN, is neither below nor above, as in Home Assistant.)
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

end HALean.Helpers.InputNumber

namespace HALean.Helpers.InputSelect
open HALean.Core HALean.Template

/--PRIMARY SPEC
For a selection helper (`input_select`): after a successful `select_option`,
`select_first`/`select_last` or `select_next`/`select_previous`, the current option is one of the
options, which are unchanged. After a successful `set_options` with a non-empty list, the current
option is one of the new options.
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

end HALean.Helpers.InputSelect

namespace HALean.Helpers.InputSelect
open HALean.Core HALean.Template

/--PRIMARY SPEC
A selection helper created from settings with at least one option, and an initial option (if any)
among them, starts with its current option among the options, whether or not a previous state is
restored. Whenever the current option is among the options, the helper's state is that option,
never `unknown`.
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
leave the value within the bounds that are set. A successful `set_value` (whatever the bounds)
stores exactly the requested value, which is within the bounds, and leaves the settings unchanged.
(A new counter may start outside its bounds, as in Home Assistant.)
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

end HALean.Helpers.Counter

namespace HALean.Helpers.Counter
open HALean.Core HALean.Template

/--PRIMARY SPEC
When a counter has a maximum, the value it computes for its next state is never above that
maximum.
-/
def _root_.HALeanSpec.counter_clamp_le_max : Prop :=
  ∀ {c : Config} {m : Int} (hm : c.maximum = some m) (v : Int),
    clamp c v ≤ m

end HALean.Helpers.Counter

namespace HALean.Helpers.Counter
open HALean.Core HALean.Template

/--PRIMARY SPEC
When a counter has a minimum that is not above its maximum (if it has one), the value it computes
for its next state is never below that minimum.
-/
def _root_.HALeanSpec.counter_min_le_clamp : Prop :=
  ∀ {c : Config} {m : Int} (hm : c.minimum = some m) (hM : ∀ M', c.maximum = some M' → m ≤ M') (v : Int),
    m ≤ clamp c v

end HALean.Helpers.Counter

namespace HALean.Helpers.Timer
open HALean.Core HALean.Template

/--PRIMARY SPEC
Cancelling or finishing a timer leaves it idle, with nothing scheduled, no remaining time and no
end time, set back to its configured duration, and its callback is never due.
-/
def _root_.HALeanSpec.timer_idle_after_cancel : Prop :=
  (∀ (e : Entity),
    (toIdle e).state = .idle ∧ (toIdle e).scheduled = false ∧ (toIdle e).remaining = none ∧
    (toIdle e).end_ = none ∧ (toIdle e).running = e.cfg.duration)
  ∧ (∀ (e : Entity) (now : Int),
    (toIdle e).due now = false)

end HALean.Helpers.Timer
