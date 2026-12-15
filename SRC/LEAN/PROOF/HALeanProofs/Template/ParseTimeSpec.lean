/-
  `dt_util.parse_time` (`HALean.Template.parseTimeSeconds`), proved against what
  upstream computes: `str.split(":")` (here `List.splitOn ':'`, which splits
  the same way: `"a::b"` → `["a", "", "b"]`, `""` → `[""]`), Python's `int()`
  of the parts (`PyIntSpec`, proved in `HALean/Template/PyIntSpec.lean`) and
  `datetime.time`'s ranges.
-/
import CODE.HALean.Template.ParseTime
import PROOF.HALeanProofs.Template.PyIntSpec
import SPEC.HALeanSpec.Definitions.Text

namespace HALean.Template

/-- One part of `parse_time`: `int()` of a text of at most 4,300 digits. -/
theorem parseTimePart_iff (cs : List Char) (n : Int) :
    parseTimePart cs = some n ↔ PyIntLimitedSpec cs n := by
  unfold parseTimePart PyIntLimitedSpec MAX_STR_DIGITS
  by_cases hd : (cs.filter Char.isDigit).length ≤ 4300
  · rw [if_pos hd]
    exact ⟨fun h => ⟨(parseIntChars_iff _ _).mp h, hd⟩, fun h => (parseIntChars_iff _ _).mpr h.1⟩
  · rw [if_neg hd]
    exact ⟨fun h => (nomatch h), fun h => absurd h.2 hd⟩

/-- **`parse_time`**: `parseTimeSeconds s = some t` exactly when upstream's
`parse_time(s)` returns the time `t` seconds after midnight (for ASCII text;
`none` is upstream's `None`). -/
theorem parseTimeSeconds_spec (s : String) (t : Nat) : parseTimeSeconds s = some t ↔ ParseTimeSpec s t := by
  unfold parseTimeSeconds ParseTimeSpec
  constructor
  · intro hp
    split at hp
    · rename_i p0 p1 rest hs
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
      obtain ⟨h, hh, m, hm, sec, hsec, hr⟩ := hp
      split at hr
      · rename_i hrange
        simp only [Option.some.injEq] at hr
        refine ⟨p0, p1, rest, h, m, sec, hs, (parseTimePart_iff _ _).mp hh,
          (parseTimePart_iff _ _).mp hm, ?_, hrange.1, hrange.2.1, hrange.2.2.1, hrange.2.2.2.1,
          hrange.2.2.2.2.1, hrange.2.2.2.2.2, ?_⟩
        · cases rest with
          | nil => simp [parseTimeSecond] at hsec; exact .inl ⟨rfl, hsec.symm⟩
          | cons p2 r => exact .inr ⟨p2, r, rfl, (parseTimePart_iff _ _).mp hsec⟩
        · rw [← hr]; omega
      · cases hr
    · cases hp
  · rintro ⟨p0, p1, rest, h, m, sec, hs, h0, h1, hrest, r1, r2, r3, r4, r5, r6, ht⟩
    rw [hs]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
    refine ⟨h, (parseTimePart_iff _ _).mpr h0, m, (parseTimePart_iff _ _).mpr h1, sec, ?_, ?_⟩
    · rcases hrest with ⟨rfl, rfl⟩ | ⟨p2, r, rfl, h2⟩
      · rfl
      · exact (parseTimePart_iff _ _).mpr h2
    · rw [if_pos ⟨r1, r2, r3, r4, r5, r6⟩]
      simp only [Option.some.injEq]
      omega

/-- The statement of the spec `parseTimeSeconds_iff`: `parseTimeSeconds_spec`, the lemma that
the readers of time bounds (`timeBound?_fixed_iff`) share with it. -/
theorem parseTimeSeconds_iff (s : String) (t : Nat) : parseTimeSeconds s = some t ↔ ParseTimeSpec s t :=
  parseTimeSeconds_spec s t

end HALean.Template
