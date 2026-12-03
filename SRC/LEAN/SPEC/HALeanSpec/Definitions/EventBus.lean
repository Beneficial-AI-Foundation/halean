/-
  The event bus: delivery counts, removed listeners and well-formedness.

  Definitions used only to state specs (moved here from the proof files, with
  their names and namespaces unchanged, so the proofs and the specs share them).
-/
import CODE.HALean.Core.EventBus

namespace HALean.Core.EventBus

/-- `x` is a listener entry somewhere in the table. -/
def InTable (x : Job) (t : Table) : Prop := ∃ p ∈ t, x ∈ p.2

end HALean.Core.EventBus

namespace HALean.Core.EventBus

/-- Deliveries to the one-time listener job `k`. -/
def onceCount (k : Nat) (ds : List Delivery) : Nat :=
  (ds.filter fun d => d.once && d.job == k).length

end HALean.Core.EventBus

namespace HALean.Core.EventBus

/-- Deliveries to job `k` (any kind). -/
def jobCount (k : Nat) (ds : List Delivery) : Nat := (ds.filter fun d => d.job == k).length

end HALean.Core.EventBus

namespace HALean.Core.EventBus

/-- Job `k` is not in the table, and its key is never handed out again. -/
def Gone (k : Nat) (b : Bus) : Prop := (∀ x, InTable x b.listeners → x.key ≠ k) ∧ k < b.nextKey

end HALean.Core.EventBus

namespace HALean.Core.EventBus

/-- No two listeners in a list share a key. -/
def KeysDistinct (l : List Job) : Prop := l.Pairwise fun x y => x.key ≠ y.key

end HALean.Core.EventBus

namespace HALean.Core.EventBus

/-- Every entry holding job `k` is under `et` and is the entry `Table.get et`
finds. -/
def Canon (t : Table) (et : String) (k : Nat) : Prop :=
  ∀ p ∈ t, ∀ x ∈ p.2, x.key = k → p.1 = et ∧ p.2 = t.get et

end HALean.Core.EventBus

namespace HALean.Core.EventBus

/-- **Well-formedness.** Keys in the table were handed out already, no list
holds a key twice, and every stored remove callback `(et, k)` names a key
handed out already whose listener, wherever it is, is in the entry for `et`
that `Table.get` finds. -/
structure WF (b : Bus) : Prop where
  lt : ∀ x, InTable x b.listeners → x.key < b.nextKey
  distinct : ∀ p ∈ b.listeners, KeysDistinct p.2
  handles : ∀ h ∈ b.handles, h.2.2 < b.nextKey ∧ Canon b.listeners h.2.1 h.2.2

end HALean.Core.EventBus
