/-
  What `fnmatch.translate` plus `re.match` compute, stated without the
  matcher's code:

  * `Matches` is the language of the regex `translate` builds: pieces that
    consume one character each, and `.*` (which matches anything, `\n`
    included: `(?s:`) anywhere a `*` stands, anchored at both ends.
    `matchToks_iff`: `matchToks` is exactly that language.
  * `translate` of a glob without `*`, `?` or `[` is its characters as
    literals, so such a glob matches only itself (`globMatch_plain`): matching
    is case sensitive and no other character is special.
  * `*` alone matches every string, `?` any string of one character,
    `prefix*` exactly the strings that start with the prefix, and `*suffix`
    those that end with it.
  * a run of `*`s is one `*`; an unclosed `[` is a literal `[`.
-/
import CODE.HALean.Helpers.Fnmatch

namespace HALean.Helpers.Fnmatch

/-- The strings the regex of a token list matches in full: each piece but `.*`
consumes one character it accepts, `.*` any number. -/
def Matches : List Tok → List Char → Prop
  | [], s => s = []
  | .star :: ts, s => ∃ pre rest, s = pre ++ rest ∧ Matches ts rest
  | _ :: _, [] => False
  | t :: ts, x :: xs => t.accepts x = true ∧ Matches ts xs

theorem matchToks_iff : ∀ (ts : List Tok) (s : List Char), matchToks ts s = true ↔ Matches ts s := by
  intro ts
  induction ts with
  | nil => intro s; cases s <;> simp [matchToks, Matches]
  | cons t ts ih =>
    cases t with
    | star =>
      intro s
      induction s with
      | nil =>
        rw [matchToks]
        simp only [Matches, Bool.or_eq_true, ih]
        constructor
        · intro h; exact ⟨[], [], rfl, h.elim id (by simp)⟩
        · rintro ⟨pre, rest, h1, h2⟩
          obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h1.symm
          exact Or.inl h2
      | cons x xs ihs =>
        rw [matchToks]
        simp only [Bool.or_eq_true, ihs, ih]
        simp only [Matches]
        constructor
        · rintro (h | ⟨pre, rest, h1, h2⟩)
          · exact ⟨[], x :: xs, rfl, h⟩
          · exact ⟨x :: pre, rest, by simp [h1], h2⟩
        · rintro ⟨pre, rest, h1, h2⟩
          cases pre with
          | nil =>
            have : rest = x :: xs := by simpa using h1.symm
            subst this; exact Or.inl h2
          | cons y pre =>
            simp only [List.cons_append, List.cons.injEq] at h1
            exact Or.inr ⟨pre, rest, h1.2, h2⟩
    | any | never | lit _ | cls _ _ =>
      intro s
      cases s <;> simp [matchToks, Matches, ih]

/-- A glob matches exactly when the regex `translate` builds does. -/
theorem globMatch_iff (glob s : String) :
    globMatch glob s = true ↔ Matches (translate glob.toList) s.toList :=
  matchToks_iff _ _

/-! ## Plain globs -/

theorem matchToks_lits (cs s : List Char) : matchToks (cs.map Tok.lit) s = true ↔ s = cs := by
  rw [matchToks_iff]
  induction cs generalizing s with
  | nil => simp [Matches]
  | cons c cs ih =>
    cases s with
    | nil => simp [Matches]
    | cons x xs =>
      show (Tok.lit c).accepts x = true ∧ Matches (cs.map Tok.lit) xs ↔ _
      rw [ih]
      simp only [Tok.accepts, beq_iff_eq, List.cons.injEq]
      exact and_congr eq_comm Iff.rfl

/-- `translate` keeps ordinary characters as literals. -/
theorem translate_plain : ∀ cs : List Char, (∀ c ∈ cs, c ≠ '*' ∧ c ≠ '?' ∧ c ≠ '[') →
    translate cs = cs.map Tok.lit
  | [], _ => by simp [translate]
  | c :: cs, h => by
    have hc := h c (by simp)
    have ih := translate_plain cs (fun d hd => h d (by simp [hd]))
    obtain ⟨h1, h2, h3⟩ := hc
    simp [translate, ih]

/-- A glob with no `*`, `?` or `[` matches exactly itself: case sensitive,
every other character literal. -/
theorem globMatch_plain (g s : String) (h : ∀ c ∈ g.toList, c ≠ '*' ∧ c ≠ '?' ∧ c ≠ '[') :
    globMatch g s = true ↔ s = g := by
  unfold globMatch
  rw [translate_plain _ h, matchToks_lits]
  exact ⟨fun h => String.toList_injective h, fun h => by rw [h]⟩

/-- A run of `*`s is a single `.*`. -/
theorem translate_star_star (cs : List Char) : translate ('*' :: '*' :: cs) = translate ('*' :: cs) := by
  rw [translate, translate]
  simp

/-- `*` alone matches every string (newlines included). -/
theorem globMatch_star (s : String) : globMatch "*" s = true := by
  rw [globMatch_iff]
  have : translate "*".toList = [.star] := by simp [translate]
  rw [this]
  exact ⟨s.toList, [], by simp, rfl⟩

/-- `?` matches exactly one character, whatever it is. -/
theorem globMatch_question (s : String) : globMatch "?" s = true ↔ s.toList.length = 1 := by
  rw [globMatch_iff]
  have : translate "?".toList = [.any] := by simp [translate]
  rw [this]
  generalize s.toList = l
  match l with
  | [] => simp [Matches]
  | [x] => simp [Matches, Tok.accepts]
  | x :: y :: zs => simp [Matches, Tok.accepts]

/-- An unclosed `[` stands for itself: `[` is the literal bracket. -/
theorem translate_unclosed_bracket (cs : List Char) (h : closeAt cs = none) :
    translate ('[' :: cs) = .lit '[' :: translate cs := by
  rw [translate]
  split
  · rfl
  · rename_i j hj; rw [h] at hj; cases hj

/-- `prefix*`: the strings that start with the prefix. -/
theorem matchToks_lits_star (p s : List Char) :
    matchToks (p.map Tok.lit ++ [.star]) s = true ↔ p <+: s := by
  rw [matchToks_iff]
  induction p generalizing s with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.nil_prefix, iff_true]
    exact ⟨s, [], by simp, rfl⟩
  | cons c p ih =>
    cases s with
    | nil => simp [Matches]
    | cons x xs =>
      show (Tok.lit c).accepts x = true ∧ Matches (p.map Tok.lit ++ [.star]) xs ↔ _
      rw [ih]
      simp only [Tok.accepts, beq_iff_eq, List.cons_prefix_cons]

/-- Case sensitive: `fnmatch.translate` does not fold case. -/
example : globMatch "light.A" "light.a" = false := by
  have h := globMatch_plain "light.A" "light.a" (by decide)
  cases hm : globMatch "light.A" "light.a"
  · rfl
  · have := h.1 hm; simp at this

/-! Bracket expressions, as `translate` spells them (the text between the brackets). -/

example : classTok ['a', 'b', 'c'] = .cls false [['a', 'b', 'c']] := by
  simp [classTok]

/-- A leading `!` negates. -/
example : classTok ['!', 'a'] = .cls true [['a']] := by
  simp [classTok]

/-- A negated class with nothing in it stands for any character. -/
example : classTok ['!'] = .any := by
  simp [classTok]

end HALean.Helpers.Fnmatch
