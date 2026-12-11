/-
  The specs of HALean: what is proved, as `def <name> : Prop` statements about
  `CODE.HALean`, each with an English description. PRIMARY specs (the roots of the
  dependency graph, SRC/LEAN/SPEC/DEPENDENCIES.md) are in SPECS_FOR_HUMANS, sorted
  into Security, Privacy, Stability and Correctness; SECONDARY specs, used by the proofs
  of others, are in SECONDARY_SPECS. Their proofs are in `PROOF.HALeanProofs.Specs`.
-/
import SPEC.HALeanSpec.Definitions.Conditions
import SPEC.HALeanSpec.Definitions.Engine
import SPEC.HALeanSpec.Definitions.EntityIds
import SPEC.HALeanSpec.Definitions.EventBus
import SPEC.HALeanSpec.Definitions.Hass
import SPEC.HALeanSpec.Definitions.Helpers
import SPEC.HALeanSpec.Definitions.ServiceRegistry
import SPEC.HALeanSpec.Definitions.Text
import SPEC.HALeanSpec.SECONDARY_SPECS.Conditions
import SPEC.HALeanSpec.SECONDARY_SPECS.EventBus
import SPEC.HALeanSpec.SECONDARY_SPECS.EventDelivery
import SPEC.HALeanSpec.SECONDARY_SPECS.Helpers
import SPEC.HALeanSpec.SECONDARY_SPECS.RunLimits
import SPEC.HALeanSpec.SECONDARY_SPECS.Scheduler
import SPEC.HALeanSpec.SECONDARY_SPECS.ServiceRegistry
import SPEC.HALeanSpec.SECONDARY_SPECS.StateMachine
import SPEC.HALeanSpec.SECONDARY_SPECS.Templates
import SPEC.HALeanSpec.SECONDARY_SPECS.TextParsing
import SPEC.HALeanSpec.SPECS_FOR_HUMANS.Correctness.Conditions
import SPEC.HALeanSpec.SPECS_FOR_HUMANS.Correctness.EntityIds
import SPEC.HALeanSpec.SPECS_FOR_HUMANS.Correctness.EventBus
import SPEC.HALeanSpec.SPECS_FOR_HUMANS.Correctness.EventDelivery
import SPEC.HALeanSpec.SPECS_FOR_HUMANS.Correctness.Helpers
import SPEC.HALeanSpec.SPECS_FOR_HUMANS.Correctness.RunModes
import SPEC.HALeanSpec.SPECS_FOR_HUMANS.Correctness.Scheduler
import SPEC.HALeanSpec.SPECS_FOR_HUMANS.Correctness.ServiceRegistry
import SPEC.HALeanSpec.SPECS_FOR_HUMANS.Correctness.StateMachine
import SPEC.HALeanSpec.SPECS_FOR_HUMANS.Correctness.Templates
import SPEC.HALeanSpec.SPECS_FOR_HUMANS.Correctness.TextParsing
import SPEC.HALeanSpec.SPECS_FOR_HUMANS.Correctness.Triggers
import SPEC.HALeanSpec.SPECS_FOR_HUMANS.Security.InputValidation
import SPEC.HALeanSpec.SPECS_FOR_HUMANS.Stability.RunLimits
