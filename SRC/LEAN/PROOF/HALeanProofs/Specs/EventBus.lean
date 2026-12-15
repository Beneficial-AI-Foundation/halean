/-
  Proofs of the specs about: Event bus. Each one is the theorem that was proved before the
  specs existed (in the files next to this folder), typed by its spec.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.All

namespace HALeanProofs

theorem once_at_most_once : HALeanSpec.once_at_most_once := by
  delta HALeanSpec.once_at_most_once; exact ⟨HALean.Core.EventBus.once_at_most_once, HALean.Core.EventBus.once_at_most_once_listen⟩

theorem unsub_silent : HALeanSpec.unsub_silent := by
  delta HALeanSpec.unsub_silent; exact HALean.Core.EventBus.unsub_silent

theorem gone_silent : HALeanSpec.gone_silent := by
  delta HALeanSpec.gone_silent; exact HALean.Core.EventBus.gone_silent

theorem unsub_gone : HALeanSpec.unsub_gone := by
  delta HALeanSpec.unsub_gone; exact HALean.Core.EventBus.unsub_gone_later

theorem reachable_wf : HALeanSpec.reachable_wf := by
  delta HALeanSpec.reachable_wf; exact HALean.Core.EventBus.reachable_wf

theorem unsub_gone_wf : HALeanSpec.unsub_gone_wf := by
  delta HALeanSpec.unsub_gone_wf; exact HALean.Core.EventBus.unsub_gone_wf

theorem unsub_gone_reachable : HALeanSpec.unsub_gone_reachable := by
  delta HALeanSpec.unsub_gone_reachable; exact HALean.Core.EventBus.unsub_gone_reachable

theorem snapshot_match_all : HALeanSpec.snapshot_match_all := by
  delta HALeanSpec.snapshot_match_all; exact ⟨HALean.Core.EventBus.snapshot_match_all_literal.1, HALean.Core.EventBus.snapshot_match_all_literal.2, fun _ _ _ => rfl, fun now b f ctx hd hl => HALean.Core.EventBus.asyncFire_entry now b f ctx hd hl, HALean.Core.Hass.fireInternal_first, HALean.Core.EventBus.dispatch_deliveries, HALean.Core.EventBus.asyncFire_queue_nil⟩

theorem unsub_keeps_others : HALeanSpec.unsub_keeps_others := by
  delta HALeanSpec.unsub_keeps_others; exact HALean.Core.EventBus.unsub_keeps_others

theorem once_leaves_table : HALeanSpec.once_leaves_table := by
  delta HALeanSpec.once_leaves_table; exact ⟨HALean.Core.EventBus.once_leaves_table, HALean.Core.EventBus.once_leaves_table_listen⟩

end HALeanProofs
