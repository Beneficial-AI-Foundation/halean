/-
  Entity ids

  Which entity ids and domains are valid, and how an entity id splits.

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

namespace HALean.Core


end HALean.Core

namespace HALean.Core

/--PRIMARY SPEC
A domain (such as `light`) passes HALean's `valid_domain` check exactly when it matches Home
Assistant's pattern with `\d` read as the ASCII digits: non-empty, made of lower-case letters a-z,
digits 0-9 and underscores, not starting or ending with an underscore, with no double underscore
after the first character; one final line break is allowed, as in Python. Python's `\d` also
matches other Unicode digits, which Home Assistant accepts and HALean refuses. The pattern is
written out in Lean (`DomainRe`); that it is Home Assistant's pattern is checked by reading and
tests, not proved.
-/
def _root_.HALeanSpec.validDomain_iff : Prop :=
  ∀ (s : String),
    validDomain s = true ↔ DomainRe s.toList

end HALean.Core

namespace HALean.Core

/--PRIMARY SPEC
HALean's `splitEntityId` gives the domain and the object id exactly when the id is the domain, a
dot and the object id, the domain contains no dot, and neither part is empty. That this is what
Home Assistant's `split_entity_id` does is checked by reading and tests, not proved.
-/
def _root_.HALeanSpec.splitEntityId_some : Prop :=
  ∀ (s d o : String),
    splitEntityId s = some (d, o) ↔
    s.toList = d.toList ++ '.' :: o.toList ∧ '.' ∉ d.toList ∧ d ≠ "" ∧ o ≠ ""

end HALean.Core

namespace HALean.Automation

/--PRIMARY SPEC
An entity id written in an automation's config is accepted exactly when it is ASCII and its
lower-cased form is a valid entity id; the accepted value is that lower-cased form.
-/
def _root_.HALeanSpec.cvEntityIdStr_iff : Prop :=
  ∀ s l : String, cvEntityIdStr s = .ok l ↔
    (s.toList.all fun c => c.toNat < 128) = true ∧ l = s.toLower ∧ HALean.Core.EntityIdRe l.toList

end HALean.Automation
