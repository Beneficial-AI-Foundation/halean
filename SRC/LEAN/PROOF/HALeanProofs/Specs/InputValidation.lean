/-
  Proofs of the specs about: Input validation. Each one is the theorem that was proved before the
  specs existed (in the files next to this folder), typed by its spec.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.All

namespace HALeanProofs

theorem schema_in_not_in_exact : HALeanSpec.schema_in_not_in_exact := by
  delta HALeanSpec.schema_in_not_in_exact; exact ⟨HALean.Core.checkIn_ok_iff, HALean.Core.checkNotIn_ok_iff⟩

theorem schema_range_enforced : HALeanSpec.schema_range_enforced := by
  delta HALeanSpec.schema_range_enforced; exact ⟨HALean.Core.checkRange_ok, HALean.Core.checkRange_min, HALean.Core.checkRange_max, HALean.Core.checkRange_not_number⟩

theorem schema_coerce_int_gives_int : HALeanSpec.schema_coerce_int_gives_int := by
  delta HALeanSpec.schema_coerce_int_gives_int; exact HALean.Core.checkCoerce_int

theorem schema_port_range : HALeanSpec.schema_port_range := by
  delta HALeanSpec.schema_port_range; exact HALean.Core.checkPort_range

theorem schema_ensure_list : HALeanSpec.schema_ensure_list := by
  delta HALeanSpec.schema_ensure_list; exact HALean.Core.ensureList_is_list

end HALeanProofs
