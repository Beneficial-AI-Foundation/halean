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

/--PRIMARY SPEC
An entity id (such as `light.kitchen`) is accepted exactly when it matches Home Assistant's
pattern: a domain and an object id separated by a dot, each made of lower-case letters a-z, digits
0-9 and underscores, not starting or ending with an underscore, with no double underscore after
the first character; one final line break is allowed, as in Python.
-/
def _root_.HALeanSpec.validEntityId_iff : Prop :=
  ∀ (s : String),
    validEntityId s = true ↔ EntityIdRe s.toList

end HALean.Core

namespace HALean.Core

/--PRIMARY SPEC
A domain (such as `light`) is accepted exactly when it matches Home Assistant's pattern: lower-
case letters a-z, digits 0-9 and underscores, not starting or ending with an underscore, with no
double underscore after the first character; one final line break is allowed, as in Python.
-/
def _root_.HALeanSpec.validDomain_iff : Prop :=
  ∀ (s : String),
    validDomain s = true ↔ DomainRe s.toList

end HALean.Core

namespace HALean.Core

/--PRIMARY SPEC
Splitting an entity id gives the domain and the object id exactly when the id is the domain, a dot
and the object id, the domain contains no dot, and neither part is empty.
-/
def _root_.HALeanSpec.splitEntityId_some : Prop :=
  ∀ (s d o : String),
    splitEntityId s = some (d, o) ↔
    s.toList = d.toList ++ '.' :: o.toList ∧ '.' ∉ d.toList ∧ d ≠ "" ∧ o ≠ ""

end HALean.Core
