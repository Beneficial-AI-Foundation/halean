/-
  Helpers (secondary specs: used by the proofs of other specs)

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

namespace HALean.Helpers.Counter
open HALean.Core HALean.Template

/--SECONDARY SPEC
When a counter has a maximum, the value it computes for its next state is never above that
maximum.
-/
def _root_.HALeanSpec.counter_clamp_le_max : Prop :=
  ∀ {c : Config} {m : Int} (hm : c.maximum = some m) (v : Int),
    clamp c v ≤ m

end HALean.Helpers.Counter

namespace HALean.Helpers.Counter
open HALean.Core HALean.Template

/--SECONDARY SPEC
When a counter has a minimum that is not above its maximum (if it has one), the value it computes
for its next state is never below that minimum.
-/
def _root_.HALeanSpec.counter_min_le_clamp : Prop :=
  ∀ {c : Config} {m : Int} (hm : c.minimum = some m) (hM : ∀ M', c.maximum = some M' → m ≤ M') (v : Int),
    m ≤ clamp c v

end HALean.Helpers.Counter

namespace HALean.Helpers
open HALean.Core HALean.Template

/--SECONDARY SPEC
A helper service call (`Helpers.call`) whose data passes the entity-service schema and whose
`entity_id` names one entity of the called domain (and the call is not a `reload`, and the helper
supports its arguments) runs that service's handler on that one entity, writes what the handler
asks to write, and then runs the timers' callbacks that are due. (Stated for explicit targets;
`entity_id: all` is covered by `selectTargets_all_in_domain` and `helpers_call_stays_in_domain`.
Home Assistant is modelled, not run: the check of the data by the partial schema is a hypothesis.)
-/
def _root_.HALeanSpec.helpers_call_bridge : Prop :=
  ∀ (h : Helpers) (d s n : String) (data : List (String × Value)) (now : Int)
    (fields : List Field) (validated : List (String × Value)) (ids : List String) (i : Nat) (x : Ent),
    h.loaded.contains d.toLower = true →
    (s.toLower == "reload" && d.toLower != Counter.DOMAIN) = false →
    (servicesOf d.toLower).find? (·.1 == s.toLower) = some (n, fields) →
    validateEntityCall fields data = .ok validated →
    targetOf validated = .ok (.ids ids) →
    selectTargets (h.entities.map fun e => if e.domain == d.toLower then e.entityId else "") (.ids ids) = [i] →
    unsupportedArgs h d.toLower s.toLower (serviceArgs validated) [i] = none →
    h.entities[i]? = some x →
    h.call d s data now =
      let r := runService d.toLower s.toLower (serviceArgs validated) now x
      let a := applyEffects { h with entities := h.entities.set i r.1 } r.2.1
      let t := a.1.tick now
      .ok t.1 (a.2 ++ t.2) r.2.2

end HALean.Helpers

