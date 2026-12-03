/-
  `fnmatch.translate(glob)` and matching its regex, for the standard
  library's `fnmatch` as Python 3.14 ships it (the version HA 2026.10 runs
  on). `entityfilter.py` and `entity_values.py` compile globs with
  `re.compile(fnmatch.translate(glob))` and call `.match(entity_id)`.

  The regex `translate` returns is `(?s:...)\z`: a sequence of pieces that each
  consume exactly one character (`.`, a literal, a `[...]` class) and `*`s
  (`.*`, atomic `(?>.*?...)` groups), anchored at both ends. HALean reads that
  regex as a token list (`Tok`) and matches the tokens directly, so the regex
  engine is not involved.

  Two details are kept exactly because they are visible:
  * a bracket expression is parsed as `translate` does (a leading `!`, a
    literal `]` first, ranges, the "remove empty ranges" pass, an unclosed `[`
    standing for itself), and `Tok.cls` keeps the chunks `translate` joins
    with `-` so that two globs have equal tokens exactly when their regexes
    are the same string (`EntityValues` keys a dict by the compiled pattern);
  * matching is case sensitive and `?`, `*` and negated classes match `\n`.
-/
namespace HALean.Helpers.Fnmatch

/-- One piece of the regex `translate` builds. -/
inductive Tok where
  /-- `.*` (a run of `*`s is one token) -/
  | star
  /-- `.` : `?`, or a negated class with nothing in it -/
  | any
  /-- `(?!)` : a class with nothing in it, never matches -/
  | never
  /-- a literal character (`re.escape(c)`; also an unclosed `[`) -/
  | lit (c : Char)
  /-- `[...]` / `[^...]`: the chunks of the bracket text, joined by `-` in the
  regex (a chunk's own characters are literal). Without `neg` the first chunk
  is the text after any `!`. -/
  | cls (neg : Bool) (chunks : List (List Char))
  deriving BEq, DecidableEq, Repr

/-- The characters a class contains: every character of every chunk, and the
range from the last character of a chunk to the first of the next one. -/
def classRanges : List (List Char) → List (Char × Char)
  | [] => []
  | c :: rest =>
    c.map (fun x => (x, x)) ++
      (match c.getLast?, rest with
       | some l, d :: _ => (match d.head? with | some f => [(l, f)] | none => []) ++ classRanges rest
       | _, _ => classRanges rest)

/-- Whether a character is in the class (ignoring `neg`). -/
def inClass (chunks : List (List Char)) (x : Char) : Bool :=
  (classRanges chunks).any fun r => r.1 ≤ x && x ≤ r.2

/-- A token consumes exactly the one character `x` (`star` is not one). -/
def Tok.accepts : Tok → Char → Bool
  | .star, _ => false
  | .any, _ => true
  | .never, _ => false
  | .lit c, x => c == x
  | .cls neg chunks, x => neg != inClass chunks x

/-- Match the whole input (`\z`; `re.match` of `(?s:...)\z`). -/
def matchToks : List Tok → List Char → Bool
  | [], s => s.isEmpty
  | .star :: ts, s => matchToks ts s || (match s with | [] => false | _ :: t => matchToks (.star :: ts) t)
  | _ :: _, [] => false
  | t :: ts, x :: xs => t.accepts x && matchToks ts xs
termination_by ts s => (s.length, ts.length)

/-! ## Parsing a glob as `translate` does -/

/-- Index of the first `-` from position `skip` on. -/
def dashAt (rest : List Char) (skip : Nat) : Option Nat :=
  ((rest.drop skip).findIdx? (· == '-')).map (· + skip)

/-- The chunk loop of `translate`: split at a `-` found from index `skip`, then
continue 2 characters after the one following the dash. -/
def splitChunks (rest : List Char) (skip : Nat) : List (List Char) :=
  match h : dashAt rest skip with
  | none => [rest]
  | some k => rest.take k :: splitChunks (rest.drop (k + 1)) 2
termination_by rest.length
decreasing_by
  all_goals simp_wf
  have : k < rest.length := by
    unfold dashAt at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨i, hi, rfl⟩ := h
    have := List.findIdx?_eq_some_iff_findIdx_eq.1 hi
    have h2 := this.1
    simp at h2
    omega
  omega

/-- The last chunk is empty only when the text ended in `-`: the dash is kept. -/
def finishChunks (cs : List (List Char)) : List (List Char) :=
  match cs.reverse with
  | [] => []
  | c :: before => if c.isEmpty then
      (match before with
       | [] => []
       | d :: bs => (bs.reverse ++ [d ++ ['-']]))
    else cs

/-- "Remove empty ranges": from the right, a chunk whose last character is
above the next chunk's first character swallows it (minus the two ends). -/
def dropEmptyRanges : List (List Char) → List (List Char)
  | [] => []
  | c :: rest =>
    match dropEmptyRanges rest with
    | d :: ds =>
      match c.getLast?, d.head? with
      | some l, some f => if l > f then (c.dropLast ++ d.tail) :: ds else c :: d :: ds
      | _, _ => c :: d :: ds
    | [] => [c]

/-- The `[...]` branch of `translate`, given the text up to the closing `]`. -/
def classTok (stuff : List Char) : Tok :=
  let chunks :=
    if stuff.contains '-' then
      let skip := if stuff.head? == some '!' then 2 else 1
      dropEmptyRanges (finishChunks (splitChunks stuff skip))
    else [stuff]
  match chunks with
  | [] => .never
  | c :: rest =>
    if c.head? == some '!' then
      if c.tail.isEmpty && rest.isEmpty then .any else .cls true (c.tail :: rest)
    else if c.isEmpty && rest.isEmpty then .never
    else .cls false chunks

/-- Index (in the text after `[`) of the `]` that closes the bracket. -/
def closeAt (cs : List Char) : Option Nat :=
  let a := if cs.head? == some '!' then 1 else 0
  let b := if cs[a]? == some ']' then a + 1 else a
  ((cs.drop b).findIdx? (· == ']')).map (· + b)

theorem length_dropWhile_le' (p : Char → Bool) : ∀ cs : List Char, (cs.dropWhile p).length ≤ cs.length
  | [] => by simp
  | c :: cs => by
    simp only [List.dropWhile_cons]
    split
    · have := length_dropWhile_le' p cs; simp; omega
    · simp

/-- `fnmatch.translate`, as tokens. -/
def translate : List Char → List Tok
  | [] => []
  | '*' :: cs => .star :: translate (cs.dropWhile (· == '*'))
  | '?' :: cs => .any :: translate cs
  | '[' :: cs =>
    match h : closeAt cs with
    | none => .lit '[' :: translate cs
    | some j => classTok (cs.take j) :: translate (cs.drop (j + 1))
  | c :: cs => .lit c :: translate cs
termination_by cs => cs.length
decreasing_by
  all_goals simp_wf
  · have := length_dropWhile_le' (fun c => c == '*') cs
    omega
  · unfold closeAt at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨i, hi, rfl⟩ := h
    have := List.findIdx?_eq_some_iff_findIdx_eq.1 hi
    have h2 := this.1
    simp at h2
    omega

/-- `re.compile(fnmatch.translate(glob)).match(s)`. -/
def globMatch (glob s : String) : Bool := matchToks (translate glob.toList) s.toList

end HALean.Helpers.Fnmatch
