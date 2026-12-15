/-
  Second spec review: the schema checks, exactly (integer range, ports), and the schema runner
  of `async_call`.
-/
import SPEC.HALeanSpec
import PROOF.HALeanProofs.Core.ProbatioProofs
import PROOF.HALeanProofs.Core.ProbatioSpec
import PROOF.HALeanProofs.Core.ServiceRegistrySpec
import PROOF.HALeanProofs.Template.ValueSpec

namespace HALean.Core
open HALean.Template

theorem checkRange_int_iff (a b : Option Int) (minIncl maxIncl : Bool) (x : Int) (w : Value)
    (hb : a.isSome ∨ b.isSome) :
    checkRange (a.map .int) (b.map .int) minIncl maxIncl (.int x) = .ok w ↔
      (w = .int x ∧ (∀ a', a = some a' → if minIncl then a' ≤ x else a' < x) ∧
                    (∀ b', b = some b' → if maxIncl then x ≤ b' else x < b')) := by
  have hn : ((a.map Value.int).isNone && (b.map Value.int).isNone) = false := by
    cases a <;> cases b <;> simp_all
  unfold checkRange
  simp only [hn, Bool.false_eq_true, ite_false, Value.num?]
  have hr : rangeOk (a.map .int) (b.map .int) minIncl maxIncl (.i x) = true ↔
      ((∀ a', a = some a' → if minIncl then a' ≤ x else a' < x) ∧
       (∀ b', b = some b' → if maxIncl then x ≤ b' else x < b')) := by
    cases a <;> cases b <;> cases minIncl <;> cases maxIncl <;>
      simp [rangeOk, Value.num?, minOk, maxOk, numGe, numLt, numEq] <;> omega
  by_cases h : rangeOk (a.map .int) (b.map .int) minIncl maxIncl (.i x) = true
  · simp only [h, ite_true, pure, Except.pure, Except.ok.injEq]
    have := hr.mp h
    constructor
    · rintro rfl; exact ⟨rfl, this⟩
    · rintro ⟨rfl, _⟩; rfl
  · simp only [h, ite_false]
    constructor
    · intro h'; cases h'
    · rintro ⟨_, h2⟩
      exact absurd (hr.mpr h2) h


theorem checkPort_exact (v w : Value) (h : checkPort v = .ok w) :
    ∃ i, w = .int i ∧ 1 ≤ i ∧ i ≤ 65535 ∧ pyInt? v = .ok (some i) ∧ (∀ b, v ≠ .bool b) ∧
      (∀ f, v = .float f → (f.floor == f) = true) := by
  unfold checkPort at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · rename_i f
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · rename_i hf
      split at h
      · rename_i i hfi
        split at h
        · simp [pure, Except.pure] at h
          rename_i hi
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
          refine ⟨i, h.symm, hi.1, hi.2, by simp [pyInt?, hfi, pure, Except.pure], by intros; simp, ?_⟩
          intro f' hff
          cases hff
          simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hf
          have h2 := hf.2
          unfold bne at h2
          simpa using h2
        · simp [throw, throwThe, MonadExceptOf.throw] at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
  · rename_i hb hf
    simp only [bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i r0 hp
      split at h
      · rename_i i hi
        split at h
        · simp [pure, Except.pure] at h
          rename_i hi2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hi2
          exact ⟨hi, h.symm, hi2.1, hi2.2, hp, fun b e => hb b e, fun f' e => absurd e (hf f')⟩
        · simp [throw, throwThe, MonadExceptOf.throw] at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h


theorem asyncCall_validates : HALeanSpec.asyncCall_validates := by
  intro r a now d s svc sch hf hrc hsch
  constructor
  · intro processed hv
    simp [Registry.asyncCall, Registry.prepareCall, hf, hrc, hsch, hv]
  · intro errs hv
    simp [Registry.asyncCall, Registry.prepareCall, hf, hrc, hsch, hv]


/-! ### Python's `int()` for text and floats, and float bounds (re-review, issue 11) -/

theorem checkCoerce_int_iff (v w : Value) :
    checkCoerce .int v = .ok w ↔ ∃ i, w = .int i ∧ pyInt? v = .ok (some i) := by
  unfold checkCoerce
  simp only [bind, Except.bind]
  cases hp : pyInt? v with
  | error e => simp
  | ok r =>
    cases r with
    | none => simp [throw, throwThe, MonadExceptOf.throw]
    | some i =>
      simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨i, rfl, rfl⟩
      · rintro ⟨j, rfl, rfl⟩; rfl

theorem floatToInt?_some_iff (f : Float) (i : Int) :
    floatToInt? f = some i ↔
      (Float.isFinite' f = true ∧ ∃ q : Nat, i = (if (floatFrac f).1 then -(q : Int) else q) ∧
        q * (floatFrac f).2.2 ≤ (floatFrac f).2.1 ∧ (floatFrac f).2.1 < (q + 1) * (floatFrac f).2.2) := by
  have hd := floatFrac_den_pos f
  unfold floatToInt?
  by_cases hfin : Float.isFinite' f = true
  · simp only [hfin, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, true_and]
    constructor
    · rintro rfl
      exact ⟨(floatFrac f).2.1 / (floatFrac f).2.2, rfl, Nat.div_mul_le_self _ _,
        (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)⟩
    · rintro ⟨q, rfl, h1, h2⟩
      have : (floatFrac f).2.1 / (floatFrac f).2.2 = q := by
        apply Nat.le_antisymm
        · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr h2)
        · exact (Nat.le_div_iff_mul_le hd).mpr h1
      rw [this]
  · simp [hfin]

theorem pyInt?_str_sound (s : String) (i : Int) (h : pyInt? (.str s) = .ok (some i)) :
    PyIntSpec s.toList i := by
  unfold pyInt? at h
  simp only [bind, Except.bind] at h
  cases hr : requireSafe (.str s) with
  | error e => simp [hr] at h
  | ok u =>
    simp only [hr, pure, Except.pure, Except.ok.injEq] at h
    exact (parseIntStr_iff s i).mp ((ProbatioSpec.pyIntOfStr?_iff s i).mp h).1

theorem coerce_int_python :
    (∀ (v w : Value), checkCoerce .int v = .ok w ↔ ∃ i, w = .int i ∧ pyInt? v = .ok (some i))
    ∧ (∀ (s : String) (w : Value), checkCoerce .int (.str s) = .ok w → ∃ n, w = .int n ∧ PyIntSpec s.toList n)
    ∧ (∀ (s : String) (n : Int), safeValue (.str s) = true → (s.toList.filter Char.isDigit).length ≤ 4300 →
        PyIntSpec s.toList n → checkCoerce .int (.str s) = .ok (.int n))
    ∧ (∀ (f : Float) (w : Value), checkCoerce .int (.float f) = .ok w ↔
        (Float.isFinite' f = true ∧ ∃ q : Nat, w = .int (if (floatFrac f).1 then -(q : Int) else q) ∧
          q * (floatFrac f).2.2 ≤ (floatFrac f).2.1 ∧ (floatFrac f).2.1 < (q + 1) * (floatFrac f).2.2)) := by
  refine ⟨checkCoerce_int_iff, ?_, ?_, ?_⟩
  · intro s w h
    obtain ⟨i, rfl, hi⟩ := (checkCoerce_int_iff _ _).mp h
    exact ⟨i, rfl, pyInt?_str_sound s i hi⟩
  · intro s n hs hd hp
    apply (checkCoerce_int_iff _ _).mpr
    refine ⟨n, rfl, ?_⟩
    have h1 : pyIntOfStr? s = some n := (ProbatioSpec.pyIntOfStr?_iff s n).mpr ⟨(parseIntStr_iff s n).mpr hp, hd⟩
    simp [pyInt?, requireSafe, hs, h1, bind, Except.bind, pure, Except.pure]
  · intro f w
    rw [checkCoerce_int_iff]
    have hp : pyInt? (.float f) = .ok (floatToInt? f) := rfl
    rw [hp]
    constructor
    · rintro ⟨i, rfl, hi⟩
      have hi' : floatToInt? f = some i := by simpa using hi
      obtain ⟨hf, q, rfl, h1, h2⟩ := (floatToInt?_some_iff f i).mp hi'
      exact ⟨hf, q, rfl, h1, h2⟩
    · rintro ⟨hf, q, rfl, h1, h2⟩
      exact ⟨_, rfl, by rw [(floatToInt?_some_iff f _).mpr ⟨hf, q, rfl, h1, h2⟩]⟩

theorem port_python :
    (∀ (s : String) (w : Value), checkPort (.str s) = .ok w → ∃ i, w = .int i ∧ PyIntSpec s.toList i)
    ∧ (∀ (f : Float) (w : Value), checkPort (.float f) = .ok w →
        ∃ q : Nat, w = .int (if (floatFrac f).1 then -(q : Int) else q) ∧
          q * (floatFrac f).2.2 ≤ (floatFrac f).2.1 ∧ (floatFrac f).2.1 < (q + 1) * (floatFrac f).2.2) := by
  constructor
  · intro s w h
    obtain ⟨i, rfl, -, -, hp, -, -⟩ := checkPort_exact _ _ h
    exact ⟨i, rfl, pyInt?_str_sound s i hp⟩
  · intro f w h
    obtain ⟨i, rfl, -, -, hp, -, -⟩ := checkPort_exact _ _ h
    have hp' : floatToInt? f = some i := by
      have : pyInt? (.float f) = .ok (floatToInt? f) := rfl
      rw [this] at hp; simpa using hp
    obtain ⟨-, q, rfl, h1, h2⟩ := (floatToInt?_some_iff f i).mp hp'
    exact ⟨q, rfl, h1, h2⟩

theorem range_float_min (a x : Float) (mi ma : Bool) (w : Value) :
    checkRange (some (.float a)) none mi ma (.float x) = .ok w ↔
      (w = .float x ∧ (if mi then (a < x ∨ (x == a) = true) else a < x)) := by
  unfold checkRange
  cases mi <;>
    by_cases h1 : a < x <;> by_cases h2 : (x == a) = true <;>
    simp [rangeOk, Value.num?, minOk, numGe, numLt, numEq, h1, h2, pure, Except.pure, throw,
      throwThe, MonadExceptOf.throw, eq_comm]

theorem intCompare_gt (a b : Int) : compare a b = .gt ↔ b < a := by
  simp only [compare, compareOfLessAndEq]
  split
  · simp; omega
  · split <;> simp <;> omega

theorem intCompare_eq (a b : Int) : compare a b = .eq ↔ a = b := by
  simp only [compare, compareOfLessAndEq]
  split
  · simp; omega
  · split <;> simp <;> omega

theorem range_int_float_max (b : Int) (x : Float) (mi ma : Bool) (w : Value)
    (hx : Float.isFinite' x = true) :
    checkRange none (some (.int b)) mi ma (.float x) = .ok w ↔
      (w = .float x ∧
        let fl : Int := if (floatFrac x).1 then -((floatFrac x).2.1 : Int) else (floatFrac x).2.1
        if ma then fl ≤ b * (floatFrac x).2.2 else fl < b * (floatFrac x).2.2) := by
  have hnan : x.isNaN = false := by
    unfold Float.isFinite' at hx; revert hx; cases x.isNaN <;> simp
  have hinf : x.isInf = false := by
    unfold Float.isFinite' at hx; revert hx; cases x.isInf <;> simp
  have hc : cmpIntFloat b x = compare (b * (floatFrac x).2.2)
      (if (floatFrac x).1 then -((floatFrac x).2.1 : Int) else (floatFrac x).2.1) := by
    simp [cmpIntFloat, hnan, hinf]
  have hn : ((none : Option Value).isNone && (some (Value.int b)).isNone) = false := rfl
  unfold checkRange
  simp only [hn, Bool.false_eq_true, ite_false, Value.num?]
  generalize (if (floatFrac x).1 then -((floatFrac x).2.1 : Int) else ((floatFrac x).2.1 : Int)) = fl at hc ⊢
  generalize (b * ((floatFrac x).2.2 : Int)) = bd at hc ⊢
  have hr : rangeOk none (some (.int b)) mi ma (.f x) = true ↔ (if ma then fl ≤ bd else fl < bd) := by
    cases ma <;>
      simp [rangeOk, Value.num?, maxOk, numGe, numLt, numEq, hnan, hc, intCompare_gt, intCompare_eq] <;>
      omega
  by_cases h : rangeOk none (some (.int b)) mi ma (.f x) = true
  · simp only [h, ite_true, pure, Except.pure, Except.ok.injEq]
    have := hr.mp h
    constructor
    · rintro rfl; exact ⟨rfl, this⟩
    · rintro ⟨rfl, _⟩; rfl
  · simp only [h]
    constructor
    · intro h'; cases h'
    · rintro ⟨_, h2⟩
      exact absurd (hr.mpr h2) h

theorem coerce_int_value : (HALeanSpec.coerce_int_value) := by
  refine ⟨⟨fun i => rfl, fun b => rfl, ?_, fun xs w => ?_, ?_⟩, coerce_int_python⟩
  · intro w h
    have : checkCoerce .int .none = .error (inv "expected int") := rfl
    rw [this] at h; cases h
  · intro h
    have : checkCoerce .int (.list xs) = .error (inv "expected int") := rfl
    rw [this] at h; cases h
  · intro v w h
    unfold checkCoerce at h
    simp only [bind, Except.bind] at h
    cases hp : pyInt? v with
    | error e => simp [hp] at h
    | ok r =>
      cases r with
      | none => simp [hp, throw, throwThe, MonadExceptOf.throw] at h
      | some i =>
        simp only [hp, pure, Except.pure, Except.ok.injEq] at h
        exact ⟨i, h.symm, rfl⟩

theorem ensure_list_keeps_data : (HALeanSpec.ensure_list_keeps_data) := by
  refine ⟨rfl, fun xs => rfl, ?_⟩
  intro v hv
  cases v <;> first | rfl | exact absurd hv (by simp)

end HALean.Core
