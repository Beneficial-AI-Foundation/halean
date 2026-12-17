/-
  Python's case changes on any text. Translated from CPython 3.14
  `Objects/unicodeobject.c`: `do_lower`, `do_upper`, `do_title`, `do_capitalize`,
  `lower_ucs4` and `handle_capital_sigma`, over the tables of `CaseTables.lean`
  (generated from the same CPython by `SRC/TOOLS/gen_case_tables.py`).

  One character may become several (`ß`.upper() is `SS`), and a capital sigma
  lower-cases to the final form `ς` at the end of a word.
-/
import CODE.HALean.Template.Value
import CODE.HALean.Template.CaseTables

namespace HALean.Template

def parseCaseMap (t : String) : Array (Nat × List Nat) :=
  (t.splitOn ",").foldl (fun acc p => match p.splitOn "=" with
    | [a, b] => acc.push (hexNat a, (b.splitOn ".").map hexNat)
    | _ => acc) #[]

def parseCaseRanges (t : String) : Array (Nat × Nat) :=
  (t.splitOn ",").foldl (fun acc p => match p.splitOn "-" with
    | [a, b] => acc.push (hexNat a, hexNat b)
    | _ => acc) #[]

def LOWER_MAP : Array (Nat × List Nat) := parseCaseMap LOWER_MAP_TEXT
def UPPER_MAP : Array (Nat × List Nat) := parseCaseMap UPPER_MAP_TEXT
def TITLE_MAP : Array (Nat × List Nat) := parseCaseMap TITLE_MAP_TEXT
def CASED : Array (Nat × Nat) := parseCaseRanges CASED_TEXT
def CASE_IGNORABLE : Array (Nat × Nat) := parseCaseRanges CASE_IGNORABLE_TEXT

/-- The entry of code point `n` in a table sorted by code point (binary search). -/
def caseLookup (m : Array (Nat × List Nat)) (n : Nat) : Option (List Nat) := Id.run do
  let mut lo := 0
  let mut hi := m.size
  for _ in [0:32] do
    if lo ≥ hi then break
    let mid := (lo + hi) / 2
    let (a, xs) := m[mid]!
    if n < a then hi := mid
    else if n > a then lo := mid + 1
    else return some xs
  return none

/-- One character through a case table; a character without an entry is unchanged. -/
def caseMapChar (m : Array (Nat × List Nat)) (c : Char) : List Char :=
  match caseLookup m c.toNat with
  | some xs => xs.map Char.ofNat
  | none => [c]

/-- `_PyUnicode_IsCased` -/
def isCased (c : Char) : Bool := inRanges CASED c.toNat

/-- `_PyUnicode_IsCaseIgnorable` -/
def isCaseIgnorable (c : Char) : Bool := inRanges CASE_IGNORABLE c.toNat

/-- `handle_capital_sigma`: whether a capital sigma is the last letter of a word.
`before` holds the characters before it, nearest first; `after` those after it. -/
def finalSigma (before after : List Char) : Bool :=
  (match before.dropWhile isCaseIgnorable with
    | c :: _ => isCased c
    | [] => false) &&
  (match after.dropWhile isCaseIgnorable with
    | c :: _ => !isCased c
    | [] => true)

/-- `lower_ucs4`: the lower case of `c` where it stands. -/
def lowerAt (before : List Char) (c : Char) (after : List Char) : List Char :=
  if c.toNat == 0x3A3 then [if finalSigma before after then Char.ofNat 0x3C2 else Char.ofNat 0x3C3]
  else caseMapChar LOWER_MAP c

/-- `do_lower` on the rest of a text; `before` is what precedes it, nearest first. -/
def lowerGo (before : List Char) : List Char → Array Char → Array Char
  | [], acc => acc
  | c :: rest, acc => lowerGo (c :: before) rest (acc ++ (lowerAt before c rest).toArray)

/-- `do_title`: a character after a cased one is lower-cased, any other is title-cased. -/
def titleGo (before : List Char) (prevCased : Bool) : List Char → Array Char → Array Char
  | [], acc => acc
  | c :: rest, acc =>
    let m := if prevCased then lowerAt before c rest else caseMapChar TITLE_MAP c
    titleGo (c :: before) (isCased c) rest (acc ++ m.toArray)

/-- `str.lower()` -/
def pyLowerU (s : String) : String := String.ofList (lowerGo [] s.toList #[]).toList

/-- `str.upper()` -/
def pyUpperU (s : String) : String := String.ofList (s.toList.flatMap (caseMapChar UPPER_MAP))

/-- `str.title()` -/
def pyTitleU (s : String) : String := String.ofList (titleGo [] false s.toList #[]).toList

/-- `str.capitalize()`: the first character in title case, the rest in lower case. -/
def pyCapitalizeU (s : String) : String :=
  match s.toList with
  | [] => ""
  | c :: cs => String.ofList (caseMapChar TITLE_MAP c ++ (lowerGo [c] cs #[]).toList)

/-- Jinja's `do_title`: the text is split at runs of `-`, whitespace and opening brackets
(`_word_beginning_split_re`), and each piece is `item[0].upper() + item[1:].lower()`. -/
def jinjaTitleU (isDelim : Char → Bool) (s : String) : String :=
  String.ofList ((s.toList.splitBy fun a b => isDelim a == isDelim b).flatMap fun item =>
    match item with
    | [] => []
    | c :: cs => caseMapChar UPPER_MAP c ++ (lowerGo [] cs #[]).toList)

end HALean.Template
