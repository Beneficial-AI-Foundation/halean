/-
  Triggers

  What a state trigger matches.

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

namespace HALean.Automation
open Lean

/--PRIMARY SPEC
In a state trigger, `not_to` (or `not_from`) with a list of states matches exactly the states that
`to` (or `from`) with the same list does not match, and a state match with no list given (no `to`,
`from`, `not_to` or `not_from`) matches every state. `to` (or `from`) with a list matches exactly
the states equal, under Python's `==`, to one of its members. In the configuration, a trigger in
which `to` and `not_to` (or `from` and `not_from`) are both present, even as `null`, is refused, as
in Home Assistant; otherwise `to`/`from` given means that list is used, else `not_to`/`not_from`
given means its list inverted, else every state matches; a change whose old or new state does not match is ignored by the trigger, and a
trigger with none of `to`, `from`, `not_to` and `not_from`, and with no `attribute` or `for`, fires
on every change of its entities, attribute-only changes included (a trigger with only `not_to:
["on"]` does not: it is the complement of its list). (Python's `==` here is HALean's `pyJsonEq`, a
`partial` function, and which keys the trigger decoder passes to this reading is not proved.)
-/
def _root_.HALeanSpec.state_match_from_to : Prop :=
  ((∀ (vs : List Json) (v : Json),
    StateMatch.matches { values := some vs, invert := true } v
    = !StateMatch.matches { values := some vs, invert := false } v)
  ∧ (∀ (v : Json),
    StateMatch.matches {} v = true))
  ∧ (∀ (vs : List Json) (v : Json),
      StateMatch.matches { values := some vs, invert := false } v = vs.any (pyJsonEq · v))
  ∧ (∀ (xs : Array Json) (i : Bool),
      processStateMatch (.arr xs) i = { values := some xs.toList, invert := i })
  ∧ (∀ (j : Json) (pos neg : String) (v : Json), field? j pos = some v → v ≠ .null →
      stateMatch j pos neg = processStateMatch v false)
  ∧ (∀ (j : Json) (pos neg : String) (v : Json), ¬ Given j pos → field? j neg = some v → v ≠ .null →
      stateMatch j pos neg = processStateMatch v true)
  ∧ (∀ (j : Json) (pos neg : String), ¬ Given j pos → ¬ Given j neg → stateMatch j pos neg = {})
  ∧ (∀ (o : Owner) (t : Trigger) (eid : String) (old new : Option EntityState) (e : Engine)
       (acc : List Cmd) (eids : List String) (fromM toM : StateMatch) (matchAll : Bool)
       (attr : Option String) (forP : Option ForPeriod) (fko : Bool),
      t.kind = .state eids fromM toM matchAll attr forP fko →
      (fromM.matches (valueOf attr old) = false ∨ toM.matches (valueOf attr new) = false) →
      (onStateTrigger o t eid old new).run (e, acc) = ((), (e, acc)))
  ∧ (∀ (o : Owner) (t : Trigger) (eid : String) (old new : Option EntityState) (e : Engine)
       (acc : List Cmd) (eids : List String) (fko : Bool),
      t.kind = .state eids {} {} true none none fko → eid ∈ eids →
      (onStateTrigger o t eid old new).run (e, acc) =
        (fire o (stateTriggerVars t eid old new none .none)).run (e, acc))

end HALean.Automation
