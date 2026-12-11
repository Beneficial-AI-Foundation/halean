/-
  `cv.entity_id` on one item, as automation configs apply it (`cvEntityIdStr`): an id is
  accepted exactly when it is ASCII and its lower-cased form is a valid entity id, and the
  accepted value is that lower-cased form.
-/
import CODE.HALean.Automation.Config
import PROOF.HALeanProofs.Core.StateSpec

namespace HALean.Automation

theorem cvEntityIdStr_iff (s l : String) :
    cvEntityIdStr s = .ok l ↔
      (s.toList.all fun c => c.toNat < 128) = true ∧ l = s.toLower ∧ HALean.Core.EntityIdRe l.toList := by
  unfold cvEntityIdStr
  by_cases ha : s.toList.all (fun c => decide (c.toNat < 128)) = true
  · by_cases hv : Template.validEntityId s.toLower = true
    · simp only [ha, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        bind, Except.bind, Except.ok.injEq, true_and]
      constructor
      · rintro rfl; exact ⟨rfl, (HALean.Core.validEntityId_iff _).1 hv⟩
      · rintro ⟨rfl, _⟩; rfl
    · have hv' : ¬ HALean.Core.EntityIdRe s.toLower.toList := fun h =>
        hv ((HALean.Core.validEntityId_iff _).2 h)
      simp only [ha, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, throw, throwThe,
        MonadExceptOf.throw, bind, Except.bind, true_and]
      constructor
      · intro h; cases h
      · rintro ⟨rfl, h⟩; exact absurd h hv'
  · simp only [ha, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; exact nomatch h

end HALean.Automation
