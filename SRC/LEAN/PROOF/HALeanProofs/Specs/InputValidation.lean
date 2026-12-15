/-
  Proofs of the specs about: Input validation. Each one is the theorem that was proved before the
  specs existed (in the files next to this folder), typed by its spec.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.All

namespace HALeanProofs

theorem schema_in_not_in_exact : HALeanSpec.schema_in_not_in_exact := by
  delta HALeanSpec.schema_in_not_in_exact; exact ⟨⟨HALean.Core.checkIn_ok_iff, HALean.Core.checkNotIn_ok_iff⟩, HALean.Core.asyncCall_validates⟩

theorem schema_range_enforced : HALeanSpec.schema_range_enforced := by
  delta HALeanSpec.schema_range_enforced; exact ⟨⟨⟨HALean.Core.checkRange_ok, HALean.Core.checkRange_min, HALean.Core.checkRange_max, HALean.Core.checkRange_not_number, HALean.Core.checkRange_int_iff, HALean.Core.asyncCall_validates⟩,
    HALean.Core.range_float_min, HALean.Core.range_int_float_max⟩,
    HALean.Core.range_float_max, HALean.Core.range_int_float_min, HALean.Core.range_float_int_min,
    HALean.Core.range_float_int_max, HALean.Core.range_two_bounds⟩

theorem schema_coerce_int_gives_int : HALeanSpec.schema_coerce_int_gives_int := by
  delta HALeanSpec.schema_coerce_int_gives_int; exact ⟨HALean.Core.checkCoerce_int, HALean.Core.asyncCall_validates⟩

theorem schema_port_range : HALeanSpec.schema_port_range := by
  delta HALeanSpec.schema_port_range; exact ⟨⟨⟨HALean.Core.checkPort_exact, HALean.Core.ProbatioSpec.checkPort_int_iff, HALean.Core.asyncCall_validates⟩,
    HALean.Core.port_python⟩, HALean.Core.checkPort_shape⟩

theorem schema_ensure_list : HALeanSpec.schema_ensure_list := by
  delta HALeanSpec.schema_ensure_list; exact HALean.Core.ensureList_is_list

theorem coerce_int_value : HALeanSpec.coerce_int_value := by
  delta HALeanSpec.coerce_int_value; exact HALean.Core.coerce_int_value

theorem ensure_list_keeps_data : HALeanSpec.ensure_list_keeps_data := by
  delta HALeanSpec.ensure_list_keeps_data; exact HALean.Core.ensure_list_keeps_data

end HALeanProofs
