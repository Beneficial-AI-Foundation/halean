/-
  `homeassistant/helpers/redact.py`: `partial_redact` and `async_redact_data`.

  Python objects are modelled by `Data`: `None`, a string, a list, a mapping
  (insertion-ordered, string keys) and `other` for everything else (numbers,
  booleans, tuples, ...: `async_redact_data` returns those as they are, and a
  tuple is not a `list`). `HALean.Template.Value` is not used: it carries
  floats, states and iterators that redaction never inspects, and its dict keys
  would need Python equality. Non-string keys are not modelled.

  `to_redact` is either an iterable of keys (`ToRedact.keys`: `key in to_redact`
  by membership, the value becomes `REDACTED`) or a mapping from keys to
  functions (`ToRedact.fns`: the value becomes `to_redact[key](value)`). A
  function is a pure `Data → Data`.
-/
namespace HALean.Helpers.Redact

/-- `REDACTED` -/
def REDACTED : String := "**REDACTED**"

/-- `str[:n]` and `str[n:]` for a negative `n` count from the end. -/
def pyTake (l : List Char) (n : Int) : List Char :=
  if n ≥ 0 then l.take n.toNat else l.take (l.length - (-n).toNat)

def pyDrop (l : List Char) (n : Int) : List Char :=
  if n ≥ 0 then l.drop n.toNat else l.drop (l.length - (-n).toNat)

/-- `partial_redact(x, unmasked_prefix, unmasked_suffix)` for a string `x`;
`partial_redact` of anything else is `REDACTED`. -/
def partialRedactStr (x : String) (pre suf : Int := 4) : String :=
  let unmasked := pre + suf
  let cs := x.toList
  if (cs.length : Int) < unmasked * 2 then REDACTED
  else if pre == 0 && suf == 0 then REDACTED
  else
    -- `x[-unmasked_suffix:] if unmasked_suffix else ""`: the last `suf` characters
    let suffix := if suf != 0 then pyDrop cs (-suf) else []
    String.ofList (pyTake cs pre) ++ "***" ++ String.ofList suffix

/-- The Python objects `async_redact_data` looks at. -/
inductive Data where
  | none
  | str (s : String)
  | list (xs : List Data)
  | map (kvs : List (String × Data))
  | other (repr : String)
  deriving Inhabited

/-- `partial_redact(x)` on any object. -/
def partialRedact (x : Data) (pre suf : Int := 4) : String :=
  match x with
  | .str s => partialRedactStr s pre suf
  | _ => REDACTED

inductive ToRedact where
  | keys (ks : List String)
  | fns (fs : List (String × (Data → Data)))

/-- `key in to_redact` -/
def ToRedact.contains (t : ToRedact) (k : String) : Bool :=
  match t with
  | .keys ks => ks.contains k
  | .fns fs => fs.any (·.1 == k)

/-- What a listed key's value becomes. -/
def ToRedact.apply (t : ToRedact) (k : String) (v : Data) : Data :=
  match t with
  | .keys _ => .str REDACTED
  | .fns fs => match fs.find? (·.1 == k) with
    | some f => f.2 v
    | none => v

mutual
/-- `async_redact_data(data, to_redact)` -/
def redact (t : ToRedact) : Data → Data
  | .list xs => .list (redactList t xs)
  | .map kvs => .map (redactMap t kvs)
  | d => d

/-- `[async_redact_data(item, to_redact) for item in items]` -/
def redactList (t : ToRedact) : List Data → List Data
  | [] => []
  | x :: xs => redact t x :: redactList t xs

/-- The loop over `redacted.items()`. -/
def redactMap (t : ToRedact) : List (String × Data) → List (String × Data)
  | [] => []
  | (k, v) :: rest => (k, redactValue t k v) :: redactMap t rest

/-- One iteration of that loop. `None` and `""` are skipped; a listed key is
redacted whatever its value; otherwise mappings and lists are walked. -/
def redactValue (t : ToRedact) (k : String) : Data → Data
  | .none => .none
  | .str s => if s == "" then .str s else if t.contains k then t.apply k (.str s) else .str s
  | .other r => if t.contains k then t.apply k (.other r) else .other r
  | .list xs => if t.contains k then t.apply k (.list xs) else .list (redactList t xs)
  | .map kvs => if t.contains k then t.apply k (.map kvs) else .map (redactMap t kvs)
end

end HALean.Helpers.Redact
