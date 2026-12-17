/-
  Rendering. Translated from:
    * `helpers/template/__init__.py`  – `Template.async_render`, `_parse_result`,
      `_cached_parse_result`, `render_complex`, `is_template_string`
    * `helpers/template/states.py`    – `AllStates`, `DomainStates`,
      `TemplateStateBase.__getitem__`, `_get_state_if_valid`
    * `helpers/template/extensions/state.py` – `is_state`, `state_attr`,
      `is_state_attr`, `has_value`
    * `helpers/template/extensions/type_cast.py` – `float`, `int`, `is_number`
    * `helpers/template/extensions/math.py` – `round` (`forgiving_round`)
    * `helpers/template/extensions/functional.py` – `iif`
    * `helpers/template/extensions/math.py` – `min`/`max` (`min_max_from_filter`)
    * `helpers/template/extensions/state.py` – `expand`
    * `core.py` – `StateMachine.get` (case-insensitive fallback, for `expand`)
    * `helpers/template/helpers.py` – `forgiving_boolean`, `result_as_boolean`
  and from Jinja2 itself (the evaluator, builtin filters and tests, sandboxed
  `getattr`/`getitem`, `Undefined`).

  Every name, filter and test a template uses is checked at load time
  (`check`); anything outside the supported set is rejected, never guessed.
-/
import CODE.HALean.Template.Syntax
import CODE.HALean.Template.DateParse
import CODE.HALean.Core.State
import CODE.HALean.Template.ParseTime
import CODE.HALean.Template.CvBoolean
import CODE.HALean.Template.Case
open Lean

namespace HALean.Template

/-- What a template can see. -/
structure Ctx where
  states : States
  /-- Variables passed to the render (`trigger`, ...), innermost first. -/
  vars : List (String × Value) := []
  /-- The clock, for `now()` (the engine's time, never a real clock). -/
  now : Instant := { utc := 0 }

inductive Signal where
  | normal | brk | cont
  deriving BEq, Inhabited

/-- `RenderInfo`: what a render read, so the template tracker knows when to
render again (`helpers/template/render_info.py`). -/
structure RInfo where
  entities : List String := []
  domains : List String := []
  domainsLifecycle : List String := []
  allStates : Bool := false
  allStatesLifecycle : Bool := false
  hasTime : Bool := false
  exception : Bool := false
  isStatic : Bool := false
  deriving Repr, Inhabited

def ALL_STATES_RATE_LIMIT : Nat := 60
def DOMAIN_STATES_RATE_LIMIT : Nat := 1

/-- `RenderInfo._freeze`: the rate limit in seconds. -/
def RInfo.rateLimit (i : RInfo) : Option Nat :=
  if i.isStatic then none
  else if i.allStates || i.exception then some ALL_STATES_RATE_LIMIT
  else if !i.domains.isEmpty || !i.domainsLifecycle.isEmpty then some DOMAIN_STATES_RATE_LIMIT
  else none

def domainOf (eid : String) : String := (eid.splitOn ".").headD ""

/-- `RenderInfo.filter` after `_freeze`. -/
def RInfo.filter (i : RInfo) (eid : String) : Bool :=
  if i.isStatic || i.exception || i.allStates then true
  else if !i.domains.isEmpty then i.domains.contains (domainOf eid) || i.entities.contains eid
  else i.entities.contains eid

/-- `RenderInfo.filter_lifecycle` after `_freeze`. -/
def RInfo.filterLifecycle (i : RInfo) (eid : String) : Bool :=
  if i.isStatic || i.exception || i.allStatesLifecycle then true
  else i.domainsLifecycle.contains (domainOf eid)

/-- Whether the tracker's state listeners (`_render_infos_to_track_states`)
deliver a change of `eid` at all. While a rate-limit timer is pending the
domain and all-states listeners are suppressed. -/
def RInfo.listens (i : RInfo) (eid : String) (rateLimited : Bool) : Bool :=
  if rateLimited then i.entities.contains eid
  else i.allStates || i.allStatesLifecycle || i.entities.contains eid
    || i.domains.contains (domainOf eid) || i.domainsLifecycle.contains (domainOf eid)

structure RS where
  info : RInfo := {}
  /-- `namespace()` objects. -/
  heap : Array (List (String × Value)) := #[]
  out : String := ""
  /-- Loop iterations and calls, to bound runaway templates. -/
  steps : Nat := 0

abbrev R := ExceptT String (StateM RS)

/-- HA's `MAX_TEMPLATE_OUTPUT` -/
def MAX_TEMPLATE_OUTPUT : Nat := 256 * 1024

/-- Upper bound on loop iterations per render. HA has a render timeout
instead; a template hitting this would be rejected by HA's own checks. -/
def MAX_STEPS : Nat := 1000000

def collect (eid : String) : R Unit :=
  modify fun s => if s.info.entities.contains eid then s
    else { s with info := { s.info with entities := s.info.entities ++ [eid] } }

def collectDomain (d : String) (lifecycle : Bool) : R Unit :=
  modify fun s => if lifecycle then
      { s with info := { s.info with domainsLifecycle := s.info.domainsLifecycle ++ [d] } }
    else { s with info := { s.info with domains := s.info.domains ++ [d] } }

def collectAll (lifecycle : Bool) : R Unit :=
  modify fun s => if lifecycle then { s with info := { s.info with allStatesLifecycle := true } }
    else { s with info := { s.info with allStates := true } }

def collectTime : R Unit := modify fun s => { s with info := { s.info with hasTime := true } }

def tick : R Unit := do
  let s ← get
  if s.steps ≥ MAX_STEPS then throw "template exceeded HALean's step budget"
  set { s with steps := s.steps + 1 }

/-! ## Names -/

/-- Globals HALean implements, with HA's semantics. -/
def GLOBALS : List String :=
  ["states", "is_state", "state_attr", "is_state_attr", "has_value", "float", "int", "bool",
   "is_number", "iif", "namespace", "dict", "range",
   "now", "utcnow", "today_at", "as_timestamp", "as_datetime", "as_local", "timedelta",
   "min", "max", "expand",
   "strptime", "as_timedelta", "relative_time", "time_since", "time_until", "timedelta_string"]

/-- Functions whose result depends on the clock. HA re-renders trigger
templates using them on a timer, which HALean does not model yet, so they
are rejected in trigger templates. -/
def TIME_NAMES : List String :=
  ["now", "utcnow", "today_at", "relative_time", "time_since", "time_until"]

def FILTERS : List String :=
  ["float", "int", "bool", "is_number", "iif", "has_value", "state_attr", "states", "round",
   "default", "d", "lower", "upper", "capitalize", "title", "trim", "replace", "length", "count",
   "first", "last", "join", "list", "string", "abs", "sum",
   "map", "select", "reject", "selectattr", "rejectattr", "reverse",
   "as_timestamp", "as_datetime", "as_local", "timestamp_local", "timestamp_utc", "timestamp_custom",
   "today_at", "as_timedelta", "relative_time", "time_since", "time_until", "timedelta_string",
   "sort", "min", "max", "unique", "expand"]

def TESTS : List String :=
  ["defined", "undefined", "none", "number", "string", "boolean", "integer", "float",
   "mapping", "sequence", "iterable", "true", "false", "eq", "equalto", "==", "ne", "!=",
   "lt", "<", "lessthan", "le", "<=", "gt", ">", "greaterthan", "ge", ">=", "in",
   "divisibleby", "even", "odd", "is_state", "is_state_attr", "has_value", "is_number",
   "datetime"]

/-- `homeassistant.core.valid_domain` (proved: `HALean.Core.validDomain_iff`) -/
def validDomain (s : String) : Bool := HALean.Core.validDomain s

/-- `homeassistant.core.valid_entity_id` (proved: `HALean.Core.validEntityId_iff`) -/
def validEntityId (s : String) : Bool := HALean.Core.validEntityId s

/-! ## Errors and conversions -/

def undefErr (v : Value) : R α :=
  match v with
  | .undef n => throw s!"UndefinedError: {n} is undefined"
  | _ => throw "UndefinedError"

def strOf (v : Value) : R String :=
  match pyStr v with
  | .ok s => pure s
  | .error e => throw e

/-- `float(x)`: `none` = ValueError/TypeError (the caller decides). -/
def toFloat? (v : Value) : R (Option Float) :=
  match v with
  | .float f => pure (some f)
  | .int i => do
    let f := intToFloat i
    if f.isInf then throw "OverflowError: int too large to convert to float"
    pure (some f)
  | .bool b => pure (some (if b then 1.0 else 0.0))
  | .str s => pure (pyFloatStr s)
  | .undef _ => undefErr v
  | .opaque w => throw s!"{w} values are not supported by HALean"
  | _ => pure none

def noDefault (fn : String) (v : Value) : R α := do
  let s := (pyStr v).toOption.getD (typeName v)
  throw s!"Template error: {fn} got invalid input '{s}' but no default was specified"

/-- `cv.boolean` (`none` = `vol.Invalid`). -/
def cvBoolean (v : Value) : Option Bool :=
  match v with
  | .bool b => some b
  | .str s => cvBooleanText s  -- proved: `cvBooleanText_iff`
  | .int i => some (i != 0)
  | .float f => some (f != 0)
  | _ => none

/-- `result_as_boolean` -/
def resultAsBoolean (v : Value) : Bool :=
  match v with
  | .none => false
  | v => (cvBoolean v).getD false

/-- `jinja2.filters.do_int` with `base=10`; `none` = the default. -/
def doInt (v : Value) : R (Option Int) := do
  match v with
  | .int i => return some i
  | .bool b => return some (if b then 1 else 0)
  | .float f =>
    if f.isInf then throw "OverflowError: cannot convert float infinity to integer"
    return floatToInt? f
  | .str s =>
    match pyIntStr s with
    | some i => return some i
    | none => return (pyFloatStr s).bind floatToInt?
  | .undef _ => undefErr v
  | .opaque w => throw s!"{w} values are not supported by HALean"
  | _ => return none

/-- Python's `round(x, n)` on floats: correctly rounded, half to even on the
exact binary value (so `round(2.675, 2) == 2.67`). -/
def pyRound (f : Float) (n : Int) : Float :=
  if !Float.isFinite' f then f else
  let (neg, num, den) := floatFrac f
  -- q = round_half_even(num/den * 10^n)
  let (nn, dd) := if n ≥ 0 then (num * 10 ^ n.toNat, den) else (num, den * 10 ^ (-n).toNat)
  let q0 := nn / dd
  let r := nn % dd
  let q := if 2 * r > dd || (2 * r == dd && q0 % 2 == 1) then q0 + 1 else q0
  if n ≥ 0 then ratToFloat neg q (10 ^ n.toNat) else ratToFloat neg (q * 10 ^ (-n).toNat) 1

/-- `math.floor` / `math.ceil` of a float, as an int. -/
def floorF (f : Float) : Option Int := do
  let i ← floatToInt? f
  if intToFloat i > f then some (i - 1) else some i
def ceilF (f : Float) : Option Int := do
  let i ← floatToInt? f
  if intToFloat i < f then some (i + 1) else some i

/-! ## Attribute and item access (sandboxed, as Jinja's `getattr`/`getitem`) -/

def lookupKV (kvs : List (Value × Value)) (k : Value) : Option Value :=
  (kvs.find? (fun (k', _) => pyEq k' k)).map (·.2)

def STATE_OPAQUE : List String :=
  ["last_reported", "context", "state_with_unit",
   "format_state", "as_dict", "as_compressed_state", "json_fragment", "expire", "last_changed_timestamp",
   "last_updated_timestamp", "last_reported_timestamp", "as_dict_json", "as_compressed_state_json"]

def COLLECTABLE_STATE_ATTRIBUTES : List String :=
  ["state", "attributes", "last_changed", "last_updated", "context", "domain", "object_id", "name",
   "last_reported"]

/-- `TemplateStateBase` attributes (`__getitem__` + properties). -/
def stateAttr (s : EntityState) (collectIt : Bool) (a : String) : R Value := do
  if collectIt && COLLECTABLE_STATE_ATTRIBUTES.contains a then collect s.entityId
  match a with
  | "state" => pure (.str s.state)
  | "entity_id" => pure (.str s.entityId)
  | "attributes" => pure (Value.ofJson s.attributes)
  | "domain" => pure (.str s.domain)
  | "object_id" => pure (.str ((s.entityId.splitOn ".").getD 1 ""))
  | "last_changed" => pure (.datetime (s.lastChangedUs.getD (s.lastChanged * 1000)) (some 0))
  | "last_updated" => pure (match s.lastUpdatedUs with
      | some u => .datetime u (some 0)
      | none => .opaque "state.last_updated")
  | "name" =>
    match s.attr? "friendly_name" with
    | some j =>
      let v := Value.ofJson j
      if truthy v then pure v
      else pure (.str (((s.entityId.splitOn ".").getD 1 "").replace "_" " "))
    | none => pure (.str (((s.entityId.splitOn ".").getD 1 "").replace "_" " "))
  | a => if STATE_OPAQUE.contains a then pure (.opaque s!"state.{a}")
         else pure (.undef s!"'TemplateState object' has no attribute '{a}'")

/-- `_get_state_if_valid` -/
def stateIfValid (ctx : Ctx) (eid : String) : R Value :=
  match ctx.states.get? eid with
  | some s => pure (.state s true)
  | none =>
    if validEntityId eid then do collect eid; pure .none
    else throw s!"Invalid entity ID '{eid}'"

def RESERVED_NAMES : List String :=
  ["contextfunction", "evalcontextfunction", "environmentfunction", "jinja_pass_arg"]

def STR_METHODS : List String :=
  ["lower", "upper", "strip", "lstrip", "rstrip", "split", "startswith", "endswith", "replace",
   "title", "capitalize", "find", "rfind", "index", "rindex", "count", "join",
   "isdigit", "isdecimal", "isnumeric", "isalpha", "isalnum", "isspace", "isascii", "islower", "isupper"]

/-- The public attributes of `str` (CPython 3.14). The ones not in
`STR_METHODS` are not modelled; any other name is Undefined, as Jinja's
`getattr` makes it. -/
def STR_ATTRS : List String :=
  ["capitalize", "casefold", "center", "count", "encode", "endswith", "expandtabs", "find", "format",
   "format_map", "index", "isalnum", "isalpha", "isascii", "isdecimal", "isdigit", "isidentifier",
   "islower", "isnumeric", "isprintable", "isspace", "istitle", "isupper", "join", "ljust", "lower",
   "lstrip", "maketrans", "partition", "removeprefix", "removesuffix", "replace", "rfind", "rindex",
   "rjust", "rpartition", "rsplit", "rstrip", "split", "splitlines", "startswith", "strip",
   "swapcase", "title", "translate", "upper", "zfill"]

/-- The public attributes of `list` (CPython 3.14); `tuple` has `count` and
`index`. Only those two are modelled (the others mutate the list, which
the sandbox forbids). -/
def LIST_ATTRS : List String :=
  ["append", "clear", "copy", "count", "extend", "index", "insert", "pop", "remove", "reverse", "sort"]

/-- The public methods of `multidict.MultiDictProxy`. -/
def MULTIDICT_METHODS : List String :=
  ["copy", "get", "getall", "getone", "items", "keys", "to_dict", "values"]

def getattrV (ctx : Ctx) (v : Value) (a : String) : R Value := do
  if a.startsWith "_" then throw s!"access to attribute '{a}' is unsafe"
  match v with
  | .undef _ => undefErr v
  | .allStates =>
    if a.contains '.' then stateIfValid ctx a
    else if RESERVED_NAMES.contains a then pure .none
    else if !validDomain a then throw s!"Invalid domain name '{a}'"
    else pure (.domain a)
  | .domain d => stateIfValid ctx s!"{d}.{a}"
  | .state s c => stateAttr s c a
  | .dict kvs =>
    if ["items", "keys", "values", "get"].contains a then pure (.func s!"dict.{a}" (some v))
    else pure ((lookupKV kvs (.str a)).getD (.undef s!"'dict object' has no attribute '{a}'"))
  | .str _ =>
    if STR_METHODS.contains a then pure (.func s!"str.{a}" (some v))
    else if STR_ATTRS.contains a then throw s!"str.{a} is not supported by HALean"
    else pure (.undef s!"'str object' has no attribute '{a}'")
  | .list _ | .tuple _ =>
    if a == "count" || a == "index" then pure (.func s!"seq.{a}" (some v))
    else if LIST_ATTRS.contains a && typeName v == "list" then
      throw s!"attribute '{a}' of list is not supported by HALean"
    else pure (.undef s!"'{typeName v} object' has no attribute '{a}'")
  | .ns id => do
    let fields := (← get).heap.getD id []
    pure ((fields.find? (·.1 == a)).map (·.2) |>.getD (.undef s!"'Namespace' has no attribute '{a}'"))
  | .none => pure (.undef s!"'None' has no attribute '{a}'")
  | .pyobj c fs =>
    -- a webhook's `MultiDictProxy`: a key is read like `md[key]` (its first
    -- value); its methods are not modelled
    if c == "MultiDictProxy" && MULTIDICT_METHODS.contains a then
      throw s!"MultiDictProxy.{a} is not supported by HALean"
    pure ((fs.find? (·.1 == a)).map (·.2) |>.getD (.undef s!"'{c}' has no attribute '{a}'"))
  | .datetime us off =>
    let c := toCivil (wallOf us off)
    match a with
    | "year" => pure (.int c.year)
    | "month" => pure (.int c.month)
    | "day" => pure (.int c.day)
    | "hour" => pure (.int c.hour)
    | "minute" => pure (.int c.minute)
    | "second" => pure (.int c.second)
    | "microsecond" => pure (.int c.micro)
    | "weekday" | "isoweekday" | "timestamp" | "isoformat" | "strftime" | "replace" =>
      pure (.func s!"datetime.{a}" (some v))
    | _ => throw s!"datetime.{a} is not supported by HALean"
  | .timedelta us =>
    let (d, sec, u) := tdParts us
    match a with
    | "days" => pure (.int d)
    | "seconds" => pure (.int sec)
    | "microseconds" => pure (.int u)
    | "total_seconds" => pure (.func "timedelta.total_seconds" (some v))
    | _ => throw s!"timedelta.{a} is not supported by HALean"
  | .opaque w => throw s!"{w} values are not supported by HALean"
  | v => throw s!"attribute '{a}' of {typeName v} is not supported by HALean"

def seqIndex (xs : List α) (i : Int) : Option α :=
  let n : Int := xs.length
  let j := if i < 0 then i + n else i
  if j < 0 || j ≥ n then none else xs[j.toNat]?

/-- Public attributes of `int`, `float` and `bool` (CPython 3.14). -/
def NUMBER_ATTRS : List String :=
  ["as_integer_ratio", "bit_count", "bit_length", "conjugate", "denominator", "from_bytes",
   "from_number", "fromhex", "hex", "imag", "is_integer", "numerator", "real", "to_bytes"]

def getitemV (ctx : Ctx) (v : Value) (k : Value) : R Value := do
  match v with
  | .undef _ => undefErr v
  | .dict kvs =>
    match lookupKV kvs k with
    | some x => pure x
    | none => match k with
      | .str a => if ["items", "keys", "values", "get"].contains a then getattrV ctx v a
                  else pure (.undef s!"'dict object' has no attribute '{a}'")
      | _ => pure (.undef "'dict object' has no such item")
  | .list xs | .tuple xs =>
    match k with
    | .int i => pure ((seqIndex xs i).getD (.undef "list index out of range"))
    | .bool b => pure ((seqIndex xs (if b then 1 else 0)).getD (.undef "list index out of range"))
    | .str a => getattrV ctx v a
    | _ => pure (.undef "invalid list index")
  | .str s =>
    match k with
    | .int i => pure ((seqIndex s.toList i).map (fun c => Value.str (toString c)) |>.getD (.undef "string index out of range"))
    | .bool b => pure ((seqIndex s.toList (if b then 1 else 0)).map (fun c => Value.str (toString c)) |>.getD (.undef "string index out of range"))
    | .str a => getattrV ctx v a
    | _ => pure (.undef "invalid string index")
  | .state .. | .allStates | .domain _ | .ns _ | .pyobj _ _ =>
    match k with
    | .str a => getattrV ctx v a
    | _ => pure (.undef "invalid key")
  | .none => pure (.undef "'None' is not subscriptable")
  | .int _ | .float _ | .bool _ =>
    -- `obj[k]` raises TypeError, then the sandbox tries `getattr(obj, k)`
    match k with
    | .str a =>
      if a.startsWith "_" || NUMBER_ATTRS.contains a then
        throw s!"attribute '{a}' of {typeName v} is not supported by HALean"
      else pure (.undef s!"'{typeName v} object' has no attribute '{a}'")
    | _ => pure (.undef s!"'{typeName v}' object is not subscriptable")
  | .opaque w => throw s!"{w} values are not supported by HALean"
  | v => throw s!"indexing {typeName v} is not supported by HALean"

/-- Python slice semantics (`xs[a:b:c]`). -/
def sliceList (xs : List α) (a b c : Option Int) : Except String (List α) := do
  let n : Int := xs.length
  let step := c.getD 1
  if step == 0 then throw "slice step cannot be zero"
  let norm (i : Int) (lo hi : Int) : Int :=
    let i := if i < 0 then i + n else i
    if i < lo then lo else if i > hi then hi else i
  if step > 0 then
    let s := match a with | some i => norm i 0 n | none => 0
    let e := match b with | some i => norm i 0 n | none => n
    let idx := ((List.range ((e - s).toNat)).map Int.ofNat).filterMap fun k =>
      if (k : Int) % step == 0 then some (s + k) else none
    return idx.filterMap fun i => xs[i.toNat]?
  else
    let s := match a with | some i => norm i (-1) (n - 1) | none => n - 1
    let e := match b with | some i => norm i (-1) (n - 1) | none => -1
    let cnt := (s - e).toNat
    let idx := ((List.range cnt).map Int.ofNat).filterMap fun k =>
      if (k : Int) % (-step) == 0 then some (s - k) else none
    return idx.filterMap fun i => if i < 0 then none else xs[i.toNat]?

/-- `hass.states.async_all(domain)` / all states, in insertion order. -/
def statesOf (ctx : Ctx) (dom : Option String) : List Value :=
  (ctx.states.filter fun (_, s) => match dom with
    | some d => s.domain == d
    | none => true).map fun (_, s) => .state s false

/-- Python iteration. -/
def iterV (ctx : Ctx) (v : Value) : R (List Value) :=
  match v with
  | .range a b c => pure ((rangeItems a b c).map Value.int)
  | .gen _ xs => pure xs
  | .domain d => do collectDomain d false; pure (statesOf ctx (some d))
  | .allStates => do collectAll false; pure (statesOf ctx none)
  | .list xs | .tuple xs => pure xs
  | .str s => pure (s.toList.map fun c => .str (toString c))
  | .dict kvs => pure (kvs.map (·.1))
  | .undef _ => pure []
  | .opaque w => throw s!"{w} values are not supported by HALean"
  | .pyobj "MultiDictProxy" _ => throw "iterating a MultiDictProxy is not supported by HALean"
  | v => throw s!"'{typeName v}' object is not iterable"

def lenV (ctx : Ctx) (v : Value) : R Int :=
  match v with
  | .range a b c => pure (rangeItems a b c).length
  | .domain d => do collectDomain d true; pure (statesOf ctx (some d)).length
  | .allStates => do collectAll true; pure ctx.states.length
  | .list xs | .tuple xs => pure xs.length
  | .str s => pure s.length
  | .dict kvs => pure kvs.length
  | .gen k xs => if isDictView k then pure xs.length else throw s!"object of type '{k}' has no len()"
  | .undef _ => pure 0
  | .opaque w => throw s!"{w} values are not supported by HALean"
  | .pyobj "MultiDictProxy" _ => throw "len() of a MultiDictProxy is not supported by HALean"
  | v => throw s!"object of type '{typeName v}' has no len()"

/-- Python `x in c` -/
def containsV (ctx : Ctx) (c x : Value) : R Bool := do
  match c with
  | .str s => match x with
    | .str t => pure ((s.splitOn t).length > 1 || t.isEmpty)
    | _ => throw s!"'in <string>' requires string as left operand, not {typeName x}"
  | .dict kvs => pure ((lookupKV kvs x).isSome)
  | .undef _ => pure false
  | .pyobj "MultiDictProxy" fs => match x with
    | .str k => pure (fs.any (·.1 == k))
    | _ => pure false
  | c => do pure ((← iterV ctx c).any (pyEq · x))

/-! ## Dates and times (`helpers/template/extensions/datetime.py`, `util/dt.py`) -/

def Ctx.nowDT (ctx : Ctx) : Value := .datetime (ctx.now.utc * 1000) (some ctx.now.tzOffsetSec)

/-- Round a non-negative fraction half to even. -/
def roundHalfEven (n d : Nat) : Nat :=
  let q := n / d
  let r := n % d
  if 2 * r > d || (2 * r == d && q % 2 == 1) then q + 1 else q

/-- Exact `x * num / den` for an int or float, as microseconds, rounded half
to even (Python's timedelta and fromtimestamp rounding). -/
def scaledUs (x : Value) (num : Nat) (den : Nat := 1) : Option Int :=
  match x with
  | .int i => some (if i < 0 then -((roundHalfEven (i.natAbs * num) den : Nat) : Int) else roundHalfEven (i.natAbs * num) den)
  | .bool b => some (if b then roundHalfEven num den else 0)
  | .float f =>
    if !Float.isFinite' f then none else
    let (neg, n, dd) := floatFrac f
    let q : Int := roundHalfEven (n * num) (dd * den)
    some (if neg then -q else q)
  | _ => none

def checkDate (us : Int) (off : Option Int) : R Value := do
  let c := toCivil (wallOf us off)
  if c.year < 1 || c.year > 9999 then throw "OverflowError: date value out of range"
  pure (.datetime us off)

/-- `datetime.fromtimestamp(value, tz=UTC)`; `none` = TypeError/ValueError. -/
def utcFromTimestamp (v : Value) : Option Value := do
  let us ← match v with
    | .int _ | .bool _ | .float _ => scaledUs v 1000000
    | _ => none
  let c := toCivil us
  if c.year < 1 || c.year > 9999 then none
  pure (.datetime us (some 0))

/-- What `datetime.fromtimestamp(value, tz=UTC)` raises besides the
ValueError/TypeError of `utcFromTimestamp` (HA's callers catch only those):
OverflowError for an infinity or a value beyond `time_t`, and OSError
(EOVERFLOW from glibc's `gmtime`) when the year does not fit `struct tm`
(year - 1900 an `int`). The bounds are what CPython 3.14 on x86-64 Linux
does. -/
def fromTimestampRaises (v : Value) : R Unit := do
  if let .float f := v then
    if f.isInf then throw "OverflowError: timestamp out of range for platform time_t"
  let some us := scaledUs v 1000000 | pure ()
  let secs := Int.fdiv us 1000000
  if secs ≥ 2 ^ 63 || secs < -(2 ^ 63) then throw "OverflowError: timestamp out of range for platform time_t"
  if secs > 67768036191676799 || secs < -67768040609740800 then
    throw "OSError: [Errno 75] Value too large for defined data type"

/-- `dt_util.as_local` (with the engine's current UTC offset). -/
def asLocal (ctx : Ctx) (v : Value) : R Value :=
  match v with
  | .datetime us (some _) => pure (.datetime us (some ctx.now.tzOffsetSec))
  | .datetime wall none => pure (.datetime (wall - ctx.now.tzOffsetSec * US_PER_SEC) (some ctx.now.tzOffsetSec))
  | v => throw s!"as_local expects a datetime, got {typeName v}"

def digitsN (s : String) : Bool := !s.isEmpty && s.all Char.isDigit

/-- `dt_util.parse_datetime`. HA tries the `ciso8601` library first and then
`DATETIME_RE`; HALean translates the regex. A string that only `ciso8601`
might accept (it starts like a date) is an error rather than a guess. -/
def parseDatetime (str : String) : R (Option Value) := do
  let unsupported : R (Option Value) :=
    if str.length ≥ 4 && (str.take 4).toString.all Char.isDigit then
      throw s!"parsing '{str}' as a date/time is not supported by HALean"
    else pure none
  -- (?P<year>\d{4})-(?P<month>\d{1,2})-(?P<day>\d{1,2})[T ]...
  let some sepIdx := (str.toList.findIdx? fun c => c == 'T' || c == ' ') | unsupported
  let datePart := (str.take sepIdx).toString
  let rest := (str.drop (sepIdx + 1)).toString
  let some (y, mo, d) := (match datePart.splitOn "-" with
      | [a, b, c] => if a.length == 4 && digitsN a && b.length ≤ 2 && digitsN b && c.length ≤ 2 && digitsN c
          then some (a.toNat!, b.toNat!, c.toNat!) else none
      | _ => none) | unsupported
  -- time and zone: split off Z / +hh[:mm] / -hh[:mm]
  let (timePart, tz) :=
    if rest.endsWith "Z" then ((rest.dropEnd 1).toString, some "Z")
    else match rest.toList.findIdx? (fun c => c == '+' || c == '-') with
      | some i => ((rest.take i).toString, some (rest.drop i).toString)
      | none => (rest, none)
  let tparts := timePart.splitOn ":"
  let small (x : String) := x.length ≥ 1 && x.length ≤ 2 && digitsN x
  let some (h, mi, sec, micro) := (match tparts with
      | [a, b] => if small a && small b then some (a.toNat!, b.toNat!, 0, 0) else none
      | [a, b, c] =>
        if !(small a && small b) then none else
        match c.splitOn "." with
        | [ss] => if small ss then some (a.toNat!, b.toNat!, ss.toNat!, 0) else none
        | [ss, fr] =>
          if small ss && fr.length ≥ 1 && fr.length ≤ 12 && digitsN fr then
            let f6 := (fr.take 6).toString
            some (a.toNat!, b.toNat!, ss.toNat!, (f6 ++ "".pushn '0' (6 - f6.length)).toNat!)
          else none
        | _ => none
      | _ => none) | unsupported
  let off : Option (Option Int) := match tz with
    | none => some none
    | some "Z" => some (some 0)
    | some z =>
      let sign : Int := if z.startsWith "-" then -1 else 1
      let body := (z.drop 1).toString
      let parse (hh mm : String) : Option (Option Int) :=
        if hh.length == 2 && digitsN hh && (mm.isEmpty || (mm.length == 2 && digitsN mm))
        then some (some (sign * ((hh.toNat! * 3600 + (if mm.isEmpty then 0 else mm.toNat! * 60) : Nat) : Int)))
        else none
      match body.splitOn ":" with
      | [hm] => if hm.length == 4 then parse (hm.take 2).toString (hm.drop 2).toString
                else if hm.length == 2 then parse hm "" else none
      | [hh, mm] => parse hh mm
      | _ => none
  let some off := off | unsupported
  let c : Civil := { year := y, month := mo, day := d, hour := h, minute := mi, second := sec, micro }
  -- `ciso8601` (tried first) reads `24:00[:00[.000...]]` as the next
  -- midnight when the text has its strict shape (month, day, hour, minute
  -- and second of two digits each); the regex path would reject hour 24
  let strict := (match datePart.splitOn "-" with
      | [_, b, c] => b.length == 2 && c.length == 2
      | _ => false) && tparts.all (fun p => ((p.splitOn ".").headD "").length == 2)
  if h == 24 && mi == 0 && sec == 0 && micro == 0 && strict then
    let c0 := { c with hour := 0 }
    if c0.valid.isSome then return none
    let wall := fromCivil c0 + US_PER_DAY
    -- `datetime + timedelta(days=1)` past year 9999: OverflowError, which
    -- `parse_datetime` does not suppress
    if (toCivil wall).year > 9999 then throw "OverflowError: date value out of range"
    return some (.datetime (match off with | some o => wall - o * US_PER_SEC | none => wall) off)
  -- `datetime(**kws)` raises ValueError, which every caller catches
  if c.valid.isSome then return none
  let wall := fromCivil c
  pure (some (.datetime (match off with | some o => wall - o * US_PER_SEC | none => wall) off))

/-- `dt_util.parse_time` as (hour, minute, second): `parseTimeSeconds`. -/
def parseTime (s : String) : Option (Nat × Nat × Nat) :=
  (parseTimeSeconds s).map fun t => (t / 3600, t / 60 % 60, t % 60)

def timestampOf (v : Value) : R Float :=
  match v with
  | .datetime us (some _) => pure (ratToFloat (us < 0) us.natAbs 1000000)
  | .datetime _ none => throw "timestamps of naive datetimes (system time zone) are not supported by HALean"
  | v => throw s!"{typeName v} has no timestamp"

/-! ## Arithmetic -/

def fracOf (n : Num) : Bool × Nat × Nat :=
  match n with
  | .i v => (v < 0, v.natAbs, 1)
  | .f v => floatFrac v

/-- Python's float `//` and `%` (`float_divmod`), `b ≠ 0`: the exact floor
of a/b for finite floats. A zero quotient takes the sign of `a / b`, a zero
remainder the sign of `b`. A finite `a` over an infinite `b` is `(0, a)`, or
`(-1, b)` when the signs differ; an infinite `a` or a NaN gives NaNs. -/
def floatFloorDivMod (a b : Float) : Float × Float :=
  let nan : Float := 0.0 / 0.0
  let (na, pa, qa) := floatFrac a
  let (nb, pb, qb) := floatFrac b
  let zeroQ : Float := if na != nb then -0.0 else 0.0
  if a.isNaN || b.isNaN || a.isInf then (nan, nan)
  else if b.isInf then
    if a == 0 then (zeroQ, if nb then -0.0 else 0.0)
    else if na != nb then (-1.0, b) else (zeroQ, a)
  else
  -- a/b = (±pa*qb) / (±pb*qa)
  let num : Int := (if na then -(pa : Int) else pa) * qb
  let den : Int := (if nb then -(pb : Int) else pb) * qa
  let q := Int.fdiv num den
  let r : Int := num - q * den  -- a - q*b = r / (qa*qb)
  let modv := ratToFloat (r < 0) r.natAbs (qa * qb)
  -- Python: the remainder takes the sign of b (and -0.0 / 0.0 per sign of b)
  let modv := if modv == 0 then (if nb then -0.0 else 0.0) else modv
  (if q == 0 then zeroQ else intToFloat q, modv)

/-- `float(i)` for an int: `OverflowError` when it is too large for a double. -/
def intToFloatChk (i : Int) : R Float := do
  let f := intToFloat i
  if f.isInf then throw "OverflowError: int too large to convert to float"
  pure f

def numToFloatChk : Num → R Float
  | .i v => intToFloatChk v
  | .f v => pure v

def isOpaqueOrUndef (v : Value) : Bool :=
  match v with | .undef _ | .opaque _ => true | _ => false

def arith (op : String) (a b : Value) : R Value := do
  if let .undef _ := a then undefErr a
  if let .undef _ := b then undefErr b
  if let .opaque w := a then throw s!"{w} values are not supported by HALean"
  if let .opaque w := b then throw s!"{w} values are not supported by HALean"
  let tyErr : R Value := throw s!"unsupported operand type(s) for {op}: '{typeName a}' and '{typeName b}'"
  -- datetime / timedelta arithmetic (Python's rules and rounding)
  let tdScale (us : Int) (x : Value) (divide : Bool) : R Value := do
    match x with
    | .int _ | .bool _ =>
      let k : Int := match x with | .int i => i | .bool b => if b then 1 else 0 | _ => 0
      if divide then
        if k == 0 then throw "ZeroDivisionError: division by zero"
        let q : Int := roundHalfEven us.natAbs k.natAbs
        return .timedelta (if (us < 0) != (k < 0) then -q else q)
      else return .timedelta (us * k)
    | .float f =>
      if !Float.isFinite' f then throw "ValueError: cannot convert float NaN or infinity to integer"
      let (neg, n, d) := floatFrac f
      if divide then
        if n == 0 then throw "ZeroDivisionError: division by zero"
        let q : Int := roundHalfEven (us.natAbs * d) n
        return .timedelta (if (us < 0) != neg then -q else q)
      else
        let q : Int := roundHalfEven (us.natAbs * n) d
        return .timedelta (if (us < 0) != neg then -q else q)
    | _ => tyErr
  match op, a, b with
  | "+", .datetime us off, .timedelta d | "+", .timedelta d, .datetime us off => checkDate (us + d) off
  | "-", .datetime us off, .timedelta d => checkDate (us - d) off
  | "-", .datetime x (some _), .datetime y (some _) => return .timedelta (x - y)
  | "-", .datetime x none, .datetime y none => return .timedelta (x - y)
  | "-", .datetime .., .datetime .. => throw "TypeError: can't subtract offset-naive and offset-aware datetimes"
  | "+", .timedelta x, .timedelta y => return .timedelta (x + y)
  | "-", .timedelta x, .timedelta y => return .timedelta (x - y)
  | "*", .timedelta x, k | "*", k, .timedelta x => tdScale x k false
  | "/", .timedelta x, .timedelta y =>
    if y == 0 then throw "ZeroDivisionError: division by zero"
    return .float (ratToFloat ((x < 0) != (y < 0)) x.natAbs y.natAbs)
  | "/", .timedelta x, k => tdScale x k true
  | "//", .timedelta x, .timedelta y =>
    if y == 0 then throw "ZeroDivisionError: integer division or modulo by zero"
    return .int (Int.fdiv x y)
  | "//", .timedelta x, .int k =>
    if k == 0 then throw "ZeroDivisionError: integer division or modulo by zero"
    return .timedelta (Int.fdiv x k)
  | "%", .timedelta x, .timedelta y =>
    if y == 0 then throw "ZeroDivisionError: integer division or modulo by zero"
    return .timedelta (Int.fmod x y)
  | _, .datetime .., _ | _, _, .datetime .. | _, .timedelta _, _ | _, _, .timedelta _ => tyErr
  | "+", .str x, .str y => return .str (x ++ y)
  | "+", .list x, .list y => return .list (x ++ y)
  | "+", .tuple x, .tuple y => return .tuple (x ++ y)
  | "*", .str s, n | "*", n, .str s =>
    match n with
    | .int k => return .str (String.join (List.replicate k.toNat s))
    | .bool k => return .str (if k then s else "")
    | _ => tyErr
  | "*", .list s, n | "*", n, .list s =>
    match n with
    | .int k => return .list ((List.replicate k.toNat s).flatten)
    | _ => tyErr
  | "%", .str _, _ => throw "string formatting with % is not supported by HALean"
  | _, _, _ =>
  let some x := a.num? | tyErr
  let some y := b.num? | tyErr
  match op, x, y with
  | "+", .i p, .i q => return .int (p + q)
  | "-", .i p, .i q => return .int (p - q)
  | "*", .i p, .i q => return .int (p * q)
  | "/", .i p, .i q =>
    if q == 0 then throw "ZeroDivisionError: division by zero"
    let f := ratToFloat ((p < 0) != (q < 0)) p.natAbs q.natAbs
    if f.isInf then throw "OverflowError: integer division result too large for a float"
    return .float f
  | "//", .i p, .i q =>
    if q == 0 then throw "ZeroDivisionError: integer division or modulo by zero"
    return .int (Int.fdiv p q)
  | "%", .i p, .i q =>
    if q == 0 then throw "ZeroDivisionError: integer modulo by zero"
    return .int (Int.fmod p q)
  | "**", .i p, .i q =>
    if q ≥ 0 then
      if q > 100000 then throw "exponent too large for HALean" else return .int (p ^ q.toNat)
    else
      if p == 0 then throw "ZeroDivisionError: 0.0 cannot be raised to a negative power"
      return .float (Float.pow (← intToFloatChk p) (← intToFloatChk q))
  | _, _, _ =>
  let p ← numToFloatChk x
  let q ← numToFloatChk y
  match op with
  | "+" => return .float (p + q)
  | "-" => return .float (p - q)
  | "*" => return .float (p * q)
  | "/" => if q == 0 then throw "ZeroDivisionError: float division by zero" else return .float (p / q)
  | "//" => if q == 0 then throw "ZeroDivisionError: float floor division by zero"
            else return .float (floatFloorDivMod p q).1
  | "%" => if q == 0 then throw "ZeroDivisionError: float modulo by zero"
           else return .float (floatFloorDivMod p q).2
  | "**" =>
    if p == 0 && q < 0 then throw "ZeroDivisionError: 0.0 cannot be raised to a negative power"
    if p < 0 && Float.isFinite' q && Float.floor q != q then throw "complex results are not supported by HALean"
    let r := Float.pow p q
    -- `float_pow` checks `errno`: a finite base and exponent overflowing
    if Float.isFinite' p && Float.isFinite' q && r.isInf then
      throw "OverflowError: (34, 'Numerical result out of range')"
    return .float r
  | _ => tyErr

/-! ### `sum` (CPython 3.14's `builtin_sum_impl`)

Python's `sum` is a left fold of `+` with two fast paths: while the total
and the items are ints that fit a C `Py_ssize_t`, and, once the total is a
float, a compensated (Neumaier) sum of float and int items. So
`sum([0.1, 0.2, 0.3])` is `0.6`, not `0.1 + 0.2 + 0.3`. -/

def SSIZE_MIN : Int := -(2 ^ 63)
def SSIZE_MAX : Int := 2 ^ 63 - 1

def inSsize (i : Int) : Bool := SSIZE_MIN ≤ i && i ≤ SSIZE_MAX

/-- The general loop: `result = result + item`. -/
def sumGeneric (acc : Value) : List Value → R Value
  | [] => pure acc
  | x :: xs => do sumGeneric (← arith "+" acc x) xs

/-- `cs_add`: Neumaier's step on the running sum `hi` and compensation `lo`. -/
def csAdd (hi lo x : Float) : Float × Float :=
  let t := hi + x
  (t, if hi.abs ≥ x.abs then lo + ((hi - t) + x) else lo + ((x - t) + hi))

/-- `cs_to_double`: the compensation is added only when nonzero and finite. -/
def csToDouble (hi lo : Float) : Float :=
  if lo != 0 && Float.isFinite' lo then hi + lo else hi

/-- The float path (the total is a float). -/
def sumFloat (hi lo : Float) : List Value → R Value
  | [] => pure (.float (csToDouble hi lo))
  | x :: xs => do
    match x with
    | .float f => let (h, l) := csAdd hi lo f; sumFloat h l xs
    | .int i => let (h, l) := csAdd hi lo (← intToFloatChk i); sumFloat h l xs
    | .bool b => let (h, l) := csAdd hi lo (if b then 1.0 else 0.0); sumFloat h l xs
    | x => sumGeneric (← arith "+" (.float (csToDouble hi lo)) x) xs

/-- The int path (the total is an int in `Py_ssize_t`). -/
def sumInt (i : Int) : List Value → R Value
  | [] => pure (.int i)
  | x :: xs => do
    let b? : Option Int := match x with
      | .int b => some b
      | .bool b => some (if b then 1 else 0)
      | _ => none
    match b? with
    | some b =>
      if inSsize b && inSsize (i + b) then sumInt (i + b) xs
      -- the total leaves `Py_ssize_t`: an int, then the general loop
      else sumGeneric (.int (i + b)) xs
    | none =>
      match ← arith "+" (.int i) x with
      | .float f => sumFloat f 0 xs
      | r => sumGeneric r xs

def pySum (start : Value) (items : List Value) : R Value := do
  match start with
  | .str _ => throw "TypeError: sum() can't sum strings [use ''.join(seq) instead]"
  | .int i => if inSsize i then sumInt i items else sumGeneric start items
  | .float f => sumFloat f 0 items
  | _ => sumGeneric start items

/-- `==` / `!=` HALean cannot decide: `Event` has no `__eq__` (identity,
which HALean does not model: two events can look alike), and multidict's
equality is not modelled. -/
def eqRefusal (a b : Value) : Option String :=
  match a, b with
  | .pyobj "Event" _, .pyobj "Event" _ =>
    some "comparing two Event objects (by identity) is not supported by HALean"
  | .pyobj "MultiDictProxy" _, .pyobj "MultiDictProxy" _ | .pyobj "MultiDictProxy" _, .dict _
  | .dict _, .pyobj "MultiDictProxy" _ => some "comparing a MultiDictProxy is not supported by HALean"
  | _, _ => none

def cmpOp (ctx : Ctx) (op : String) (a b : Value) : R Bool := do
  let lt (x y : Value) : R Bool :=
    if isOpaqueOrUndef x || isOpaqueOrUndef y then
      throw s!"'{op}' not supported between instances of '{typeName x}' and '{typeName y}'"
    else match pyLt x y with
      | .ok r => pure r
      | .error e => throw e
  if let .opaque w := a then throw s!"{w} values are not supported by HALean"
  if let .opaque w := b then throw s!"{w} values are not supported by HALean"
  match op with
  | "==" => match eqRefusal a b with
    | some e => throw e
    | none => pure (pyEq a b)
  | "!=" => match eqRefusal a b with
    | some e => throw e
    | none => pure (!pyEq a b)
  | "<" => lt a b
  | ">" => lt b a
  | "<=" => do pure ((← lt a b) || (pyEq a b && a.num?.isSome == b.num?.isSome))
  | ">=" => do pure ((← lt b a) || (pyEq a b && a.num?.isSome == b.num?.isSome))
  | "in" => containsV ctx b a
  | "notin" => do pure (!(← containsV ctx b a))
  | _ => throw s!"unknown comparison {op}"

/-! ## Python str methods (the predicates are ASCII only: anything else is rejected) -/

def asciiOnly (fn : String) (s : String) : R Unit :=
  if s.toList.all (fun (c : Char) => c.toNat < 128) then pure () else throw s!"{fn} on non-ASCII text is not supported by HALean"

def pyTitle (s : String) : String := Id.run do
  let mut out := ""
  let mut prevCased := false
  for c in s.toList do
    if c.isAlpha then
      out := out.push (if prevCased then c.toLower else c.toUpper)
      prevCased := true
    else
      out := out.push c
      prevCased := false
  return out

def pyCapitalize (s : String) : String :=
  match s.toList with
  | [] => ""
  | c :: cs => String.ofList (c.toUpper :: cs.map Char.toLower)

def isAsciiText (s : String) : Bool := s.toList.all (fun (c : Char) => c.toNat < 128)

/-- `str.lower()`. ASCII text takes the short path; other text goes through
CPython's Unicode case mapping (`Case.lean`). -/
def strLower (s : String) : String := if isAsciiText s then s.toLower else pyLowerU s

/-- `str.upper()` -/
def strUpper (s : String) : String := if isAsciiText s then s.toUpper else pyUpperU s

/-- `str.title()` -/
def strTitle (s : String) : String := if isAsciiText s then pyTitle s else pyTitleU s

/-- `str.capitalize()` -/
def strCapitalize (s : String) : String := if isAsciiText s then pyCapitalize s else pyCapitalizeU s

/-- `str.isspace()`: what `str.strip()` and `str.split()` treat as whitespace
(all of Unicode, `pyIsSpace`). -/
def isPyWs (c : Char) : Bool := pyIsSpace c

def pyStrip (s : String) (chars : Option String) (left right : Bool) : String :=
  let p : Char → Bool := match chars with
    | some cs => fun c => cs.contains c
    | none => isPyWs
  let l := s.toList
  let l := if left then l.dropWhile p else l
  let l := if right then (l.reverse.dropWhile p).reverse else l
  String.ofList l

/-- `str.split(sep=None, maxsplit=-1)` -/
def pySplit (s : String) (sep : Option String) (maxsplit : Int) : R (List String) := do
  match sep with
  | some "" => throw "ValueError: empty separator"
  | some sp =>
    let parts := s.splitOn sp
    if maxsplit < 0 || parts.length ≤ maxsplit.toNat + 1 then return parts
    let k := maxsplit.toNat
    return parts.take k ++ [sp.intercalate (parts.drop k)]
  | none =>
    -- runs of whitespace, no empty strings
    let mut out : Array String := #[]
    let mut cur := ""
    let mut rest := s.toList.dropWhile isPyWs
    while !rest.isEmpty do
      if maxsplit ≥ 0 && out.size == maxsplit.toNat then
        out := out.push (pyStrip (String.ofList rest) none false true); rest := []; cur := ""; break
      match rest with
      | c :: r =>
        if isPyWs c then
          out := out.push cur; cur := ""; rest := r.dropWhile isPyWs
        else cur := cur.push c; rest := r
      | [] => pure ()
    if !cur.isEmpty then out := out.push cur
    return out.toList

/-- `str.replace(old, new, count=-1)` -/
def pyReplace (s old new : String) (count : Int) : String :=
  if old.isEmpty then
    -- Python inserts `new` between every character (and at both ends)
    let cs := s.toList.map toString
    let n := if count < 0 then cs.length + 1 else min count.toNat (cs.length + 1)
    let rec go : List String → Nat → String
      | [], k => if k > 0 then new else ""
      | c :: r, k => if k > 0 then new ++ c ++ go r (k - 1) else String.join (c :: r)
    go cs n
  else
    let parts := s.splitOn old
    if count < 0 || parts.length ≤ count.toNat + 1 then new.intercalate parts
    else
      let k := count.toNat
      new.intercalate (parts.take (k + 1)) |> fun head =>
        head ++ old ++ old.intercalate (parts.drop (k + 1))

/-- CPython's `ADJUST_INDICES`: `end` clamped to `[0, len]`, `start` made
non-negative (but not clamped to `len`). -/
def adjustIndices (start stop : Int) (len : Nat) : Int × Int :=
  let n : Int := len
  let stop := if stop > n then n else if stop < 0 then max (stop + n) 0 else stop
  let start := if start < 0 then max (start + n) 0 else start
  (start, stop)

/-- Positions `i` in `[lo, hi]` where `sub` occurs in `cs`. -/
def occurrences (cs sub : List Char) (lo hi : Nat) : List Nat :=
  (List.range (hi + 1 - lo)).filterMap fun k =>
    let i := lo + k
    if (cs.drop i).take sub.length == sub && i + sub.length ≤ cs.length then some i else none

/-- `str.find`/`rfind` (`-1` when absent) and `str.count` (non-overlapping),
on code points, with `start`/`end` as CPython adjusts them. -/
def strFind (s sub : String) (start stop : Int) (rev : Bool) : Int :=
  let cs := s.toList
  let sb := sub.toList
  let (st, en) := adjustIndices start stop cs.length
  if en - st < sb.length then -1 else
  let occ := occurrences cs sb st.toNat (en.toNat - sb.length)
  match (if rev then occ.getLast? else occ.head?) with
  | some i => i
  | none => -1

def strCount (s sub : String) (start stop : Int) : Int :=
  let cs := s.toList
  let sb := sub.toList
  let (st, en) := adjustIndices start stop cs.length
  if en - st < sb.length then 0 else
  if sb.isEmpty then en - st + 1 else
  -- non-overlapping, left to right
  let occ := occurrences cs sb st.toNat (en.toNat - sb.length)
  (occ.foldl (fun (acc : List Nat) i => match acc with
    | j :: _ => if i < j + sb.length then acc else i :: acc
    | [] => [i]) []).length

/-- `startswith`/`endswith` with a tuple: in order, stopping at the first
match (a later non-str is never looked at). -/
def tupleAnyMatch (m : String) (test : String → Bool) : List Value → R Bool
  | [] => pure false
  | .str q :: rest => if test q then pure true else tupleAnyMatch m test rest
  | p :: _ => throw s!"TypeError: tuple for {m} must only contain str, not {typeName p}"

/-! ## Calls -/

structure Args where
  pos : List Value
  kw : List (String × Value)

def Args.get (a : Args) (i : Nat) (k : String) : Option Value :=
  match a.pos[i]? with
  | some v => some v
  | none => (a.kw.find? (·.1 == k)).map (·.2)

def Args.check (a : Args) (fn : String) (names : List String) : R Unit := do
  if a.pos.length > names.length then throw s!"{fn}() takes at most {names.length} arguments"
  for (k, _) in a.kw do
    if !names.contains k then throw s!"{fn}() got an unexpected keyword argument '{k}'"

def needStr (fn : String) (v : Value) : R String :=
  match v with
  | .str s => pure s
  | v => throw s!"{fn} expects a string, got {typeName v}"

/-- `is_state` -/
def isState (ctx : Ctx) (eid state : Value) : R Bool := do
  let .str e := eid | return false
  collect e
  let some s := ctx.states.get? e | return false
  return pyEq (.str s.state) state ||
    (match state with
     | .list xs => xs.any (pyEq (.str s.state))
     | _ => false)

/-- `state_attr` -/
def stateAttrFn (ctx : Ctx) (eid name : Value) : R Value := do
  let .str e := eid | return .none
  collect e
  let .str n := name | return .none
  let some s := ctx.states.get? e | return .none
  return (s.attr? n).map Value.ofJson |>.getD .none

/-- `has_value` -/
def hasValue (ctx : Ctx) (eid : Value) : R Bool := do
  match eid with
  | .str e =>
    collect e
    match ctx.states.get? e with
    | some s => pure (s.state != STATE_UNAVAILABLE && s.state != STATE_UNKNOWN)
    | none => pure false
  | _ => pure false

/-- `forgiving_float` -/
def forgivingFloat (v : Value) (dflt : Option Value) : R Value := do
  match ← toFloat? v with
  | some f => return .float f
  | none => match dflt with
    | some d => return d
    | none => noDefault "float" v

/-- `forgiving_int` -/
def forgivingInt (v : Value) (dflt : Option Value) (base : Option Value) : R Value := do
  match base with
  | none | some (.int 10) => pure ()
  | some _ => throw "int() with a base other than 10 is not supported by HALean"
  match ← doInt v with
  | some i => return .int i
  | none => match dflt with
    | some d => return d
    | none => noDefault "int" v

/-- `forgiving_boolean` -/
def forgivingBool (v : Value) (dflt : Option Value) : R Value := do
  if let .opaque w := v then throw s!"{w} values are not supported by HALean"
  match cvBoolean v with
  | some b => return .bool b
  | none => match dflt with
    | some d => return d
    | none => noDefault "bool" v

/-- `is_number` -/
def isNumber (v : Value) : R Bool := do
  match ← toFloat? v with
  | some f => return Float.isFinite' f
  | none => return false

/-- `forgiving_round` -/
def forgivingRound (v : Value) (precision method dflt : Option Value) : R Value := do
  let prec : Int ← match precision with
    | none => pure 0
    | some (.int p) => pure p
    | some (.bool b) => pure (if b then 1 else 0)
    | some p => throw s!"round precision {typeName p} is not supported by HALean"
  let meth ← match method with
    | none => pure "common"
    | some (.str m) => pure m
    | some _ => pure "common"
  let fail : R Value := match dflt with
    | some d => pure d
    | none => noDefault "round" v
  -- `multiplier = float(10**precision)`, before anything else: `10**400`
  -- does not fit a float (OverflowError, not caught); `10**-400` is `0.0`
  let mult : Float ← if prec ≥ 0 then intToFloatChk (10 ^ prec.toNat)
    else pure (Float.pow 10.0 (intToFloat prec))
  let some f ← toFloat? v | fail
  -- `math.ceil`/`math.floor`/`round` of NaN raise ValueError (caught), of
  -- an infinity OverflowError (not caught)
  let whole (x : Float) : R Unit :=
    if x.isNaN then throw "nan" else if x.isInf then throw "OverflowError: cannot convert float infinity to integer"
    else pure ()
  let res : Except String Float ← tryCatch (do
      match meth with
      | "ceil" | "floor" =>
        whole (f * mult)
        let i := (if meth == "ceil" then ceilF (f * mult) else floorF (f * mult)).getD 0
        if mult == 0 then throw "ZeroDivisionError: float division by zero"
        pure (.ok (intToFloat i / mult))
      | "half" => whole (f * 2); pure (.ok (pyRound (f * 2) 0 / 2))
      | _ => pure (.ok (pyRound f prec)))
    (fun e => if e == "nan" then pure (.error e) else throw e)
  let .ok r := res | fail
  if prec != 0 then return .float r
  match floatToInt? r with
  | some i => return .int i
  | none => if r.isNaN then fail else throw "OverflowError: cannot convert float infinity to integer"

/-- `iif` -/
def iif (v : Value) (t f n : Option Value) : Value :=
  match v, n with
  | .none, some x => x
  | _, _ => if truthy v then t.getD (.bool true) else f.getD (.bool false)

/-! ## Collections: `sort`, `min`/`max`, `unique` (Jinja) and `expand` (HA) -/

def liftExcept (x : Except String α) : R α :=
  match x with
  | .ok v => pure v
  | .error e => throw e

/-- `list(x)` / `sorted(x)` / `xs += x`: like iteration, but CPython first asks
for a length hint, so `DomainStates.__len__` / `AllStates.__len__` also
record the lifecycle listener. -/
def iterVList (ctx : Ctx) (v : Value) : R (List Value) := do
  match v with
  | .domain d => collectDomain d true
  | .allStates => collectAll true
  | _ => pure ()
  iterV ctx v

/-- `jinja2.filters._prepare_attribute_parts`: a dotted path, parts made of
digits (`str.isdigit`) looked up as ints. `isdigit` also accepts non-ASCII
digits, which HALean does not model: such a part is an error. -/
def attrParts (attr : Value) : R (List Value) :=
  match attr with
  | .none => pure []
  | .str path => (path.splitOn ".").mapM fun part =>
    if part.isEmpty then pure (.str part)
    else if part.all fun c => c.isDigit then pure (.int part.toNat!)
    else if part.all fun c => c.isDigit || c.toNat ≥ 128 then
      throw s!"attribute part '{part}' (non-ASCII digits?) is not supported by HALean"
    else pure (.str part)
  | a => pure [a]

/-- The lookup inside `jinja2.filters.make_attrgetter`'s `attrgetter`: each
part through the sandboxed `getitem`, an Undefined replaced by `default`
after every step. -/
def attrPath (ctx : Ctx) (x : Value) (parts : List Value) (dflt : Option Value := none) : R Value :=
  parts.foldlM (fun cur part => do
    let r ← getitemV ctx cur part
    pure (match r, dflt with
      | .undef _, some d => (match d with | .none => r | d => d)
      | r, _ => r)) x

/-- `jinja2.filters.ignore_case`: `str.lower()` of a text. -/
def ignoreCase (v : Value) : R Value :=
  match v with
  | .str s => pure (.str (strLower s))
  | v => pure v

/-- `make_attrgetter(environment, attribute, postprocess=ignore_case if not
case_sensitive else None)` applied to one item. -/
def sortKey (ctx : Ctx) (parts : List Value) (caseSensitive : Bool) (x : Value) : R Value := do
  let k ← attrPath ctx x parts
  if caseSensitive then pure k else ignoreCase k

/-- Positional or keyword arguments of a Python function, rejecting unknown
keywords and arguments given twice (`TypeError`). -/
def Args.checkStrict (a : Args) (fn : String) (names : List String) : R Unit := do
  a.check fn names
  for (k, _) in a.kw do
    if names.idxOf k < a.pos.length then throw s!"{fn}() got multiple values for argument '{k}'"
    if (a.kw.filter (·.1 == k)).length > 1 then throw s!"{fn}() got multiple values for argument '{k}'"

/-- `jinja2.filters.do_sort`: `sorted(value, key=make_multi_attrgetter(...),
reverse=reverse)`. Every key is a list (one element per comma-separated
attribute). CPython's timsort compares only some pairs, so HALean compares
all of them first: if some pair cannot be compared (`TypeError`), any
comparison sort, timsort included, has to compare an incomparable pair too
(keys of disjoint comparable classes can only be ordered through a direct
comparison), so it raises; if the keys are not totally preordered (NaN), the
result depends on timsort's exact comparisons, which HALean does not model,
so that is an error. Otherwise the stable sort is unique. -/
def doSort (ctx : Ctx) (items : List Value) (reverse caseSensitive : Bool) (attr : Value) : R Value := do
  let parts ← match attr with
    | .str s => (s.splitOn ",").mapM fun p => attrParts (.str p)
    | a => do pure [← attrParts a]
  let keyed ← items.mapM fun x => do
    pure (Value.list (← parts.mapM fun p => sortKey ctx p caseSensitive x), x)
  let arr := keyed.toArray
  for i in [0:arr.size] do
    for j in [i+1:arr.size] do
      tick
      let a := arr[i]!.1
      let b := arr[j]!.1
      let ab ← liftExcept (pyLt a b)
      let ba ← liftExcept (pyLt b a)
      if !ab && !ba && !pyEq a b then
        throw "sorting values that are not totally ordered (NaN) is not supported by HALean"
  let lt (p q : Value × Value) : Bool := (pyLt p.1 q.1).toOption.getD false
  -- `reverse=True` keeps equal items in their original order, like CPython
  let sorted := keyed.mergeSort fun p q => if reverse then !(lt p q) else !(lt q p)
  pure (.list (sorted.map (·.2)))

/-- `jinja2.filters._min_or_max` with Python's `min`/`max`: one pass keeping
the first item whose key is strictly smaller (`<`) / larger (`>`). -/
def minOrMax (ctx : Ctx) (isMax : Bool) (items : List Value) (caseSensitive : Bool) (attr : Value) : R Value := do
  if items.isEmpty then return .undef "No aggregated item, sequence was empty."
  let parts ← attrParts attr
  let mut best : Option (Value × Value) := none
  for x in items do
    tick
    let k ← sortKey ctx parts caseSensitive x
    match best with
    | none => best := some (k, x)
    | some (bk, _) =>
      -- `k > bk` is `bk < k` for every type HALean compares
      if ← liftExcept (if isMax then pyLt bk k else pyLt k bk) then best := some (k, x)
  pure ((best.map (·.2)).getD .none)

/-- Python's `hash()` succeeds (`none`), raises `TypeError` (`some msg`), or
HALean cannot tell what a set does with the value (an error). -/
partial def hashCheck (v : Value) : R Unit :=
  match v with
  | .none | .undef _ | .bool _ | .int _ | .str _ | .datetime .. | .timedelta _ | .range .. => pure ()
  | .float f => if f.isNaN then throw "NaN in a set is not supported by HALean (identity semantics)" else pure ()
  | .tuple xs => xs.forM hashCheck
  | .list _ | .dict _ | .state .. => throw s!"TypeError: unhashable type: '{typeName v}'"
  | v => throw s!"hashing a {typeName v} is not supported by HALean"

/-- `jinja2.filters.sync_do_unique`: items whose key was not seen yet (a set
membership test: hash + `==`), as a generator. -/
def doUnique (ctx : Ctx) (items : List Value) (caseSensitive : Bool) (attr : Value) : R Value := do
  let parts ← attrParts attr
  let mut seen : Array Value := #[]
  let mut out : Array Value := #[]
  for x in items do
    tick
    let k ← sortKey ctx parts caseSensitive x
    hashCheck k
    if !(seen.any (pyEq · k)) then
      seen := seen.push k
      out := out.push x
  pure (.gen "generator" out.toList)

/-- `StateMachine.get`: the id as given, then `entity_id.lower()`. Valid ids
are ASCII, and only U+212A (Kelvin sign) lower-cases into ASCII, so other
non-ASCII ids cannot match. -/
def hassStatesGet (ctx : Ctx) (eid : String) : R (Option EntityState) :=
  match ctx.states.get? eid with
  | some s => pure (some s)
  | none =>
    if eid.contains 'K' then throw s!"looking up '{eid}' is not supported by HALean"
    else if eid.all (fun (c : Char) => c.toNat < 128) then pure (ctx.states.get? eid.toLower)
    else pure none

/-- Whether `isinstance(v, collections.abc.Iterable)` (a `str` is handled
before this is asked). -/
def isIterable (v : Value) : Bool :=
  match v with
  | .list _ | .tuple _ | .dict _ | .range .. | .gen .. | .domain _ | .allStates | .undef _ | .str _ => true
  | _ => false

/-- `StateExtension.expand`: entity ids, state objects and iterables of them
to a list of states, groups (`entity_id` attribute) and zones (`persons`)
replaced by their members. A stack (`search.pop()` takes the last item), so
the result is in the order the entities are first reached, not sorted.

HA also expands entities whose `entity_sources` say they come from the
`group` integration (light groups, ...). HALean does not know entity
sources: a non-group entity with an `entity_id` attribute is an error. -/
def expand (ctx : Ctx) (args : List Value) : R Value := do
  -- the top of the stack is the head
  let mut stack := args.reverse
  let mut found : Array (String × Value) := #[]
  while true do
    tick
    match stack with
    | [] => break
    | e :: rest =>
      stack := rest
      let (key, s, c) ← match e with
        | .str eid => do
          match ← hassStatesGet ctx eid with
          | none => collect eid; continue
          | some s => pure (eid, s, true)
        | .state s c => pure (s.entityId, s, c)
        | .opaque w => throw s!"{w} values are not supported by HALean"
        | v =>
          if isIterable v then
            stack := (← iterVList ctx v).reverse ++ stack
          continue
      if found.any (·.1 == key) then continue
      -- `entity.domain` collects on a collecting TemplateState
      if c then collect s.entityId
      let members (attrName : String) : R (List Value) := do
        match s.attr? attrName with
        | none => pure []
        | some j =>
          let v := Value.ofJson j
          -- `search += v` extends with any iterable (a str by characters)
          if truthy v then iterV ctx v else pure []
      if s.domain == "group" then
        stack := (← members "entity_id").reverse ++ stack
      else if s.domain == "zone" then
        stack := (← members "persons").reverse ++ stack
      else
        if s.hasAttr "entity_id" then
          throw s!"expand: {s.entityId} has an entity_id attribute; whether HA expands it depends on its entity source, which HALean does not know"
        collect key
        found := found.push (key, .state s c)
  pure (.list (found.toList.map (·.2)))

/-! ## More dates and times (`helpers/template/extensions/datetime.py`)

`strptime`, `as_timedelta`, `relative_time`, `time_since`, `time_until`,
`timedelta_string` and the `timedelta(...)` constructor. The parsing itself is
in `DateParse.lean`. -/

/-- Names handled by `callDateTime`. -/
def DATETIME2_NAMES : List String :=
  ["strptime", "as_timedelta", "relative_time", "time_since", "time_until", "timedelta_string", "timedelta"]

def pyErrMsg : PyErr → String
  | .valueError m | .error m => m

/-- `DateTimeExtension._datetime_as_string`, with `dt_util.get_age` (past) and
`dt_util.get_time_remaining` (future). -/
def datetimeAsString (ctx : Ctx) (v : Value) (precision : Value) (future : Bool) : R Value := do
  collectTime
  let .datetime .. := v | return v
  let v ← match v with
    | .datetime _ none => asLocal ctx v
    | v => pure v
  let .datetime us _ := v | return v
  let nowUs := ctx.now.utc * 1000
  if future then
    if nowUs > us then return v
    pure (.str (getTimestring (roundedSeconds (us - nowUs)).toNat precision))
  else
    if nowUs < us then return v
    pure (.str (getTimestring (roundedSeconds (nowUs - us)).toNat precision))

/-- The functions of `DATETIME2_NAMES`, as globals (filters pass the piped
value first). -/
def callDateTime (ctx : Ctx) (n : String) (a : Args) : R Value := do
  match n with
  | "strptime" =>
    -- `DateTimeExtension.strptime`: ValueError/TypeError give the default
    a.check n ["string", "fmt", "default"]
    let some str := a.get 0 "string" | throw "strptime() missing required argument 'string'"
    let some fmt := a.get 1 "fmt" | throw "strptime() missing required argument 'fmt'"
    let fail : R Value := match a.get 2 "default" with
      | some d => pure d
      | none => noDefault "strptime" str
    match str, fmt with
    | .str s, .str f =>
      match strptime s f with
      | .ok d => pure d
      | .error (.valueError _) => fail
      | .error (.error e) => throw e
    | _, _ => fail
  | "as_timedelta" =>
    -- `dt_util.parse_duration`; a non-string is a TypeError from `re.match`
    a.check n ["value"]
    let some v := a.get 0 "value" | throw "as_timedelta() missing required argument 'value'"
    let .str s := v | throw s!"TypeError: expected string or bytes-like object, got '{typeName v}'"
    match parseDuration s with
    | .ok (some us) => pure (.timedelta us)
    | .ok none => pure .none
    | .error e => throw (pyErrMsg e)
  | "relative_time" =>
    a.check n ["value"]
    let some v := a.get 0 "value" | throw "relative_time() missing required argument 'value'"
    datetimeAsString ctx v (.int 1) false
  | "time_since" | "time_until" =>
    a.check n ["value", "precision"]
    let some v := a.get 0 "value" | throw s!"{n}() missing required argument 'value'"
    datetimeAsString ctx v ((a.get 1 "precision").getD (.int 1)) (n == "time_until")
  | "timedelta_string" =>
    a.check n ["value", "precision"]
    let some v := a.get 0 "value" | throw "timedelta_string() missing required argument 'value'"
    let .timedelta us := v | return v
    pure (.str (getTimestring (roundedSeconds us.natAbs).toNat ((a.get 1 "precision").getD (.int 1))))
  | "timedelta" =>
    -- `timedelta(days, seconds, microseconds, milliseconds, minutes, hours, weeks)`
    let names := ["days", "seconds", "microseconds", "milliseconds", "minutes", "hours", "weeks"]
    a.check n names
    let factors : List (String × Nat) := [("microseconds", 1), ("milliseconds", 1000),
      ("seconds", 1000000), ("minutes", 60000000), ("hours", 3600000000),
      ("days", 86400000000), ("weeks", 604800000000)]
    let comps := factors.filterMap fun (k, f) =>
      (a.get (names.idxOf k) k).map fun v => (k, f, v)
    match timedeltaNew comps with
    | .ok us => pure (.timedelta us)
    | .error e => throw (pyErrMsg e)
  | _ => throw s!"calling {n} is not supported by HALean"

/-! ## The evaluator -/

mutual
partial def eval (ctx : Ctx) (e : Expr) : R Value := do
  match e with
  | .lit v => pure v
  | .name n =>
    match ctx.vars.find? (·.1 == n) with
    | some (_, v) => pure v
    | none =>
      if n == "states" then pure .allStates
      else if GLOBALS.contains n then pure (.func n none)
      else pure (.undef s!"'{n}'")
  | .list xs => return .list (← xs.mapM (eval ctx))
  | .tuple xs => return .tuple (← xs.mapM (eval ctx))
  | .dict kvs =>
    -- a dict display: keys must be hashable; an equal key (`1`, `1.0`,
    -- `True`) keeps its first spelling and takes the later value
    let mut out : Array (Value × Value) := #[]
    for (ke, ve) in kvs do
      let k ← eval ctx ke
      let v ← eval ctx ve
      hashCheck k
      match out.findIdx? (fun (k', _) => pyEq k' k) with
      | some i => out := out.modify i fun (k', _) => (k', v)
      | none => out := out.push (k, v)
    return .dict out.toList
  | .getattr x a => getattrV ctx (← eval ctx x) a
  | .getitem x k => getitemV ctx (← eval ctx x) (← eval ctx k)
  | .slice x a b c =>
    let v ← eval ctx x
    let idx (o : Option Expr) : R (Option Int) := do
      match o with
      | none => pure none
      | some ex => match ← eval ctx ex with
        | .int i => pure (some i)
        | .bool b => pure (some (if b then 1 else 0))
        | .none => pure none
        | v => throw s!"slice indices must be integers, not {typeName v}"
    let (a, b, c) := (← idx a, ← idx b, ← idx c)
    match v with
    | .list xs => match sliceList xs a b c with
      | .ok r => pure (.list r) | .error m => throw m
    | .tuple xs => match sliceList xs a b c with
      | .ok r => pure (.tuple r) | .error m => throw m
    | .str s => match sliceList s.toList a b c with
      | .ok r => pure (.str (String.ofList r)) | .error m => throw m
    | .undef _ => undefErr v
    | v => throw s!"slicing {typeName v} is not supported by HALean"
  | .call f args kwargs =>
    let fv ← eval ctx f
    let a : Args := { pos := ← args.mapM (eval ctx), kw := ← kwargs.mapM fun (k, x) => do pure (k, ← eval ctx x) }
    callV ctx fv a
  | .filter x n args kwargs =>
    -- `default` must see Undefined without failing on it
    let v ← eval ctx x
    let a : Args := { pos := ← args.mapM (eval ctx), kw := ← kwargs.mapM fun (k, x) => do pure (k, ← eval ctx x) }
    applyFilter ctx n v a
  | .test x n args negated =>
    let v ← eval ctx x
    let a ← args.mapM (eval ctx)
    let r ← applyTest ctx n v a
    pure (.bool (if negated then !r else r))
  | .neg x =>
    let v ← eval ctx x
    match v with
    | .int i => pure (.int (-i))
    | .bool b => pure (.int (if b then -1 else 0))
    | .float f => pure (.float (-f))
    | .timedelta us => pure (.timedelta (-us))
    | .undef _ => undefErr v
    | v => throw s!"bad operand type for unary -: '{typeName v}'"
  | .pos x =>
    let v ← eval ctx x
    match v with
    | .int _ | .float _ | .timedelta _ => pure v
    | .bool b => pure (.int (if b then 1 else 0))
    | .undef _ => undefErr v
    | v => throw s!"bad operand type for unary +: '{typeName v}'"
  | .binop op a b => do arith op (← eval ctx a) (← eval ctx b)
  | .concat a b => do pure (.str ((← strOf (← eval ctx a)) ++ (← strOf (← eval ctx b))))
  | .compare first rest =>
    let mut left ← eval ctx first
    for (op, ex) in rest do
      let right ← eval ctx ex
      if !(← cmpOp ctx op left right) then return .bool false
      left := right
    pure (.bool true)
  | .and a b =>
    let x ← eval ctx a
    if let .opaque w := x then throw s!"{w} values are not supported by HALean"
    if truthy x then eval ctx b else pure x
  | .or a b =>
    let x ← eval ctx a
    if let .opaque w := x then throw s!"{w} values are not supported by HALean"
    if truthy x then pure x else eval ctx b
  | .not a =>
    let x ← eval ctx a
    if let .opaque w := x then throw s!"{w} values are not supported by HALean"
    pure (.bool (!truthy x))
  | .cond c a b =>
    let cv ← eval ctx c
    if let .opaque w := cv then throw s!"{w} values are not supported by HALean"
    if truthy cv then eval ctx a
    else match b with
      | some b => eval ctx b
      | none => pure (.undef "the inline if-expression on the else branch")

partial def callV (ctx : Ctx) (f : Value) (a : Args) : R Value := do
  tick
  match f with
  | .undef _ => undefErr f
  | .allStates =>
    -- `states(entity_id, rounded=..., with_unit=...)`
    if a.pos.length > 1 || !a.kw.isEmpty then
      throw "states() with rounded/with_unit is not supported by HALean"
    let some (.str e) := a.get 0 "entity_id" | throw "states() needs an entity id"
    collect e
    match ctx.states.get? e with
    | some s => pure (.str s.state)
    | none => pure (.str STATE_UNKNOWN)
  | .func n self =>
    match n, self with
    | "is_state", _ => do
      a.check n ["entity_id", "state"]
      pure (.bool (← isState ctx ((a.get 0 "entity_id").getD .none) ((a.get 1 "state").getD .none)))
    | "state_attr", _ => do
      a.check n ["entity_id", "name"]
      stateAttrFn ctx ((a.get 0 "entity_id").getD .none) ((a.get 1 "name").getD .none)
    | "is_state_attr", _ => do
      a.check n ["entity_id", "name", "value"]
      let .str e := (a.get 0 "entity_id").getD .none | return .bool false
      collect e
      let .str nm := (a.get 1 "name").getD .none | return .bool false
      let some s := ctx.states.get? e | return .bool false
      match s.attr? nm with
      | none => return .bool false
      | some j => return .bool (pyEq (Value.ofJson j) ((a.get 2 "value").getD .none))
    | "has_value", _ => do
      a.check n ["entity_id"]
      pure (.bool (← hasValue ctx ((a.get 0 "entity_id").getD .none)))
    | "float", _ => do
      a.check n ["value", "default"]
      forgivingFloat ((a.get 0 "value").getD .none) (a.get 1 "default")
    | "int", _ => do
      a.check n ["value", "default", "base"]
      forgivingInt ((a.get 0 "value").getD .none) (a.get 1 "default") (a.get 2 "base")
    | "bool", _ => do
      a.check n ["value", "default"]
      forgivingBool ((a.get 0 "value").getD .none) (a.get 1 "default")
    | "is_number", _ => do
      a.check n ["value"]
      pure (.bool (← isNumber ((a.get 0 "value").getD .none)))
    | "iif", _ => do
      a.check n ["value", "if_true", "if_false", "if_none"]
      pure (iif ((a.get 0 "value").getD .none) (a.get 1 "if_true") (a.get 2 "if_false") (a.get 3 "if_none"))
    | "namespace", _ => do
      if !a.pos.isEmpty then throw "namespace() with positional arguments is not supported by HALean"
      let s ← get
      set { s with heap := s.heap.push a.kw }
      pure (.ns s.heap.size)
    | "now", _ => do a.check n []; collectTime; pure ctx.nowDT
    | "utcnow", _ => do a.check n []; collectTime; pure (.datetime (ctx.now.utc * 1000) (some 0))
    | "today_at", _ => do
      a.check n ["time_str"]
      collectTime
      -- `start_of_local_day()`, then the parsed time of day
      let off := ctx.now.tzOffsetSec
      let wall := ctx.now.utc * 1000 + off * US_PER_SEC
      let midnight := Int.fdiv wall US_PER_DAY * US_PER_DAY
      let ts := (a.get 0 "time_str").getD (.str "")
      if !truthy ts then return .datetime (midnight - off * US_PER_SEC) (some off)
      let tstr ← strOf ts
      match parseTime tstr with
      | some (h, m, sec) =>
        let w := midnight + ((h * 3600 + m * 60 + sec : Nat) : Int) * US_PER_SEC
        pure (.datetime (w - off * US_PER_SEC) (some off))
      | none => throw s!"ValueError: could not convert {typeName ts} to datetime: '{tstr}'"
    | "as_timestamp", _ => do
      a.check n ["value", "default"]
      let v := (a.get 0 "value").getD .none
      let fail : R Value := match a.get 1 "default" with
        | some d => pure d
        | none => noDefault "as_timestamp" v
      match v with
      | .datetime .. => pure (.float (← timestampOf v))
      | v =>
        match ← parseDatetime (← strOf v) with
        | some d => pure (.float (← timestampOf d))
        | none => fail
    | "as_datetime", _ => do
      a.check n ["value", "default"]
      let v := (a.get 0 "value").getD .none
      match v with
      | .datetime .. => pure v
      | v =>
        -- `utc_from_timestamp(float(value))`; its ValueError/TypeError fall
        -- through to `parse_datetime(value)`
        let viaFloat : Option Float ← match v with
          | .str s => pure (pyFloatStr s)
          | .int i => some <$> intToFloatChk i
          | .bool b => pure (some (if b then 1.0 else 0.0))
          | .float f => pure (some f)
          | _ => pure none
        let viaTs ← match viaFloat with
          | some f => do fromTimestampRaises (.float f); pure (utcFromTimestamp (.float f))
          | none => pure none
        match viaTs with
        | some d => pure d
        | none =>
          let parsed ← match v with
            | .str s => parseDatetime s
            | _ => pure none
          match parsed, a.get 1 "default" with
          | some d, _ => pure d
          | none, some d => pure d
          | none, none => match v with
            | .str _ => pure .none
            | v => noDefault "as_datetime" v
    | "as_local", _ => do
      a.check n ["value"]
      asLocal ctx ((a.get 0 "value").getD .none)
    | "timestamp_local" , _ | "timestamp_utc", _ | "timestamp_custom", _ => do
      let names := if n == "timestamp_custom" then ["value", "date_format", "local", "default"] else ["value", "default"]
      a.check n names
      let v := (a.get 0 "value").getD .none
      let dflt := a.get (names.length - 1) "default"
      fromTimestampRaises v
      match utcFromTimestamp v with
      | none => match dflt with
        | some d => pure d
        | none => noDefault n v
      | some d =>
        if n == "timestamp_utc" then
          let .datetime us off := d | pure d
          pure (.str (isoformat us off))
        else
          let isLocal := if n == "timestamp_local" then true else truthy ((a.get 2 "local").getD (.bool true))
          let d ← if isLocal then asLocal ctx d else pure d
          let .datetime us off := d | pure d
          if n == "timestamp_local" then pure (.str (isoformat us off))
          else
            let fmt ← strOf ((a.get 1 "date_format").getD (.str "%Y-%m-%d"))
            match strftime us off fmt with
            | .ok r => pure (.str r)
            | .error e => throw e
    | "datetime.weekday", some (.datetime us off) => pure (.int (weekdayOf (wallOf us off)))
    | "datetime.isoweekday", some (.datetime us off) => pure (.int (weekdayOf (wallOf us off) + 1))
    | "datetime.timestamp", some d => pure (.float (← timestampOf d))
    | "datetime.isoformat", some (.datetime us off) => do
      a.check "isoformat" ["sep"]
      pure (.str (isoformat us off (← strOf ((a.get 0 "sep").getD (.str "T")))))
    | "datetime.strftime", some (.datetime us off) => do
      let some f := a.get 0 "format" | throw "strftime() missing required argument 'format'"
      match strftime us off (← strOf f) with
      | .ok r => pure (.str r)
      | .error e => throw e
    | "datetime.replace", some (.datetime us off) => do
      if !a.pos.isEmpty then throw "replace() with positional arguments is not supported by HALean"
      let c := toCivil (wallOf us off)
      let mut c := c
      for (k, v) in a.kw do
        let i ← match v with
          | .int i => pure i
          | v => throw s!"TypeError: '{typeName v}' object cannot be interpreted as an integer"
        let nn := i.toNat
        if i < 0 && k != "year" then throw s!"ValueError: {k} must be non-negative"
        match k with
        | "year" => c := { c with year := i }
        | "month" => c := { c with month := nn }
        | "day" => c := { c with day := nn }
        | "hour" => c := { c with hour := nn }
        | "minute" => c := { c with minute := nn }
        | "second" => c := { c with second := nn }
        | "microsecond" => c := { c with micro := nn }
        | k => throw s!"replace({k}=...) is not supported by HALean"
      if let some e := c.valid then throw s!"ValueError: {e}"
      let wall := fromCivil c
      pure (.datetime (match off with | some o => wall - o * US_PER_SEC | none => wall) off)
    | "timedelta.total_seconds", some (.timedelta us) =>
      pure (.float (ratToFloat (us < 0) us.natAbs 1000000))
    | "range", _ => do
      -- jinja2.sandbox.safe_range
      if !a.kw.isEmpty then throw "range() takes no keyword arguments"
      let ints ← a.pos.mapM fun v => match v with
        | .int i => pure i
        | .bool b => pure (if b then 1 else 0)
        | v => throw s!"'{typeName v}' object cannot be interpreted as an integer"
      let (x, y, z) ← match ints with
        | [b] => pure (0, b, 1)
        | [x, y] => pure (x, y, 1)
        | [x, y, z] => pure (x, y, z)
        | _ => throw "range expected 1 to 3 arguments"
      if z == 0 then throw "range() arg 3 must not be zero"
      if (rangeItems x y z).length > 100000 then
        throw "Range too big. The sandbox blocks ranges larger than MAX_RANGE (100000)."
      pure (.range x y z)
    | "dict", _ => do
      if !a.pos.isEmpty then throw "dict() with positional arguments is not supported by HALean"
      pure (.dict (a.kw.map fun (k, v) => (.str k, v)))
    | "dict.items", some (.dict kvs) => pure (.gen "dict_items" (kvs.map fun (k, v) => .tuple [k, v]))
    | "dict.keys", some (.dict kvs) => pure (.gen "dict_keys" (kvs.map (·.1)))
    | "dict.values", some (.dict kvs) => pure (.gen "dict_values" (kvs.map (·.2)))
    | "loop.cycle", some (.int i) => do
      -- `LoopContext.cycle(*args)`: `args[self.index0 % len(args)]`
      if !a.kw.isEmpty then throw "cycle() got an unexpected keyword argument"
      if a.pos.isEmpty then throw "TypeError: no items for cycling given"
      pure (a.pos.getD (i % a.pos.length).toNat .none)
    | "dict.get", some (.dict kvs) => do
      let some k := (a.pos[0]? : Option Value) | throw "get expected at least 1 argument"
      pure ((lookupKV kvs k).getD ((a.pos[1]?).getD .none))
    | "min", _ | "max", _ => do
      -- `MathExtension.min_max_from_filter` around Jinja's `do_min`/`do_max`
      for (k, _) in a.kw do
        if k != "case_sensitive" && k != "attribute" then
          throw s!"{n}() got an unexpected keyword argument '{k}'"
      let items ← match a.pos with
        | [] => throw s!"{n} expected at least 1 argument, got 0"
        | [x] => iterV ctx x
        | xs => pure xs
      minOrMax ctx (n == "max") items (truthy ((a.kw.lookup "case_sensitive").getD (.bool false)))
        ((a.kw.lookup "attribute").getD .none)
    | "expand", _ => do
      if !a.kw.isEmpty then throw "expand() got an unexpected keyword argument"
      expand ctx a.pos
    | "seq.count", some (.list xs) | "seq.count", some (.tuple xs) => do
      if !a.kw.isEmpty || a.pos.length != 1 then throw "TypeError: count() takes exactly one argument"
      pure (.int (xs.filter (pyEq · (a.pos.headD .none))).length)
    | "seq.index", some (.list xs) | "seq.index", some (.tuple xs) => do
      if !a.kw.isEmpty || a.pos.isEmpty || a.pos.length > 3 then
        throw "index() with these arguments is not supported by HALean"
      let x := a.pos.headD .none
      let idx (i : Nat) (d : Int) : R Int := match (a.pos[i]? : Option Value) with
        | none => pure d
        | some (.int v) => pure v
        | some (.bool b) => pure (if b then 1 else 0)
        | some v => throw s!"TypeError: slice indices must be integers or have an __index__ method, not {typeName v}"
      -- `list.index(x, start, stop)`: indices clamped like a slice
      let n : Int := xs.length
      let clamp (i : Int) : Int := if i < 0 then max (i + n) 0 else min i n
      let lo := clamp (← idx 1 0)
      let hi := clamp (← idx 2 n)
      match ((List.range xs.length).filter fun (i : Nat) => lo ≤ (i : Int) && (i : Int) < hi && pyEq (xs.getD i .none) x).head? with
      | some i => pure (.int i)
      | none => throw s!"ValueError: {typeName (.list xs)}.index(x): x not in {typeName (.list xs)}"
    | m, some (.str s) => strMethod m s a
    | _, none => do
      if !DATETIME2_NAMES.contains n then throw s!"calling {n} is not supported by HALean"
      callDateTime ctx n a
    | _, _ => throw s!"calling {n} is not supported by HALean"
  | .opaque w => throw s!"{w} values are not supported by HALean"
  | v => throw s!"'{typeName v}' object is not callable"

partial def strMethod (m : String) (s : String) (a : Args) : R Value := do
  let optStr (i : Nat) (k : String) : R (Option String) := do
    match a.get i k with
    | none | some .none => pure none
    | some (.str x) => pure (some x)
    | some v => throw s!"{m} expects a string argument, got {typeName v}"
  -- an optional positional slice index (`None` = the default)
  let sliceArg (i : Nat) (dflt : Int) : R Int := do
    match (a.pos[i]? : Option Value) with
    | none | some .none => pure dflt
    | some (.int x) => pure x
    | some (.bool b) => pure (if b then 1 else 0)
    | some x => throw s!"TypeError: slice indices must be integers or None or have an __index__ method, not {typeName x}"
  match m with
  | "str.lower" => pure (.str (strLower s))
  | "str.upper" => pure (.str (strUpper s))
  | "str.title" => pure (.str (strTitle s))
  | "str.capitalize" => pure (.str (strCapitalize s))
  | "str.strip" => pure (.str (pyStrip s (← optStr 0 "chars") true true))
  | "str.lstrip" => pure (.str (pyStrip s (← optStr 0 "chars") true false))
  | "str.rstrip" => pure (.str (pyStrip s (← optStr 0 "chars") false true))
  | "str.split" =>
    let mx ← match a.get 1 "maxsplit" with
      | none => pure (-1 : Int)
      | some (.int i) => pure i
      | some v => throw s!"maxsplit must be an int, not {typeName v}"
    pure (.list ((← pySplit s (← optStr 0 "sep") mx).map Value.str))
  | "str.startswith" | "str.endswith" =>
    -- CPython's `tailmatch`: `s[start:end]` must have room for the prefix
    if !a.kw.isEmpty then throw s!"{m}() takes no keyword arguments"
    if a.pos.length > 3 then throw s!"{m} expected at most 3 arguments, got {a.pos.length}"
    let cs := s.toList
    let (st, en) := adjustIndices (← sliceArg 1 0) (← sliceArg 2 cs.length) cs.length
    let test (p : String) : Bool :=
      let pl := p.toList
      let en' := en - pl.length
      if en' < st then false
      else if m == "str.startswith" then (cs.drop st.toNat).take pl.length == pl
      else (cs.drop en'.toNat).take pl.length == pl
    match (a.pos[0]? : Option Value) with
    | some (.str p) => pure (.bool (test p))
    | some (.tuple ps) => pure (.bool (← tupleAnyMatch m test ps))
    | some p => throw s!"TypeError: {m} first arg must be str or a tuple of str, not {typeName p}"
    | none => throw s!"TypeError: {m} expected at least 1 argument, got 0"
  | "str.find" | "str.rfind" | "str.index" | "str.rindex" | "str.count" =>
    if !a.kw.isEmpty then throw s!"{m}() takes no keyword arguments"
    if a.pos.length > 3 then throw s!"{m} expected at most 3 arguments, got {a.pos.length}"
    let sub ← match (a.pos[0]? : Option Value) with
      | some (.str x) => pure x
      | some x => throw s!"TypeError: must be str, not {typeName x}"
      | none => throw s!"TypeError: {m} expected at least 1 argument, got 0"
    let st ← sliceArg 1 0
    let en ← sliceArg 2 s.length
    if m == "str.count" then return .int (strCount s sub st en)
    let i := strFind s sub st en (m == "str.rfind" || m == "str.rindex")
    if i < 0 && (m == "str.index" || m == "str.rindex") then throw "ValueError: substring not found"
    pure (.int i)
  | "str.join" =>
    if !a.kw.isEmpty || a.pos.length != 1 then throw "TypeError: str.join() takes exactly one argument"
    let it := a.pos.headD .none
    if let .domain _ := it then throw "str.join over states is not supported by HALean"
    if let .allStates := it then throw "str.join over states is not supported by HALean"
    let items ← iterV {states := []} it
    let mut parts : Array String := #[]
    for (x, i) in items.zipIdx do
      match x with
      | .str t => parts := parts.push t
      | x => throw s!"TypeError: sequence item {i}: expected str instance, {typeName x} found"
    pure (.str (s.intercalate parts.toList))
  | "str.isspace" => pure (.bool (!s.isEmpty && s.all pyIsSpace))
  | "str.isascii" => pure (.bool (s.all fun (c : Char) => decide (c.toNat < 128)))
  | "str.isdigit" | "str.isdecimal" | "str.isnumeric" | "str.isalpha" | "str.isalnum"
  | "str.islower" | "str.isupper" =>
    asciiOnly (m.drop 4).toString s
    if !a.pos.isEmpty || !a.kw.isEmpty then throw s!"TypeError: {m}() takes no arguments"
    let cs := s.toList
    let r := match m with
      | "str.isalpha" => !cs.isEmpty && cs.all Char.isAlpha
      | "str.isalnum" => !cs.isEmpty && cs.all Char.isAlphanum
      | "str.islower" => cs.any Char.isLower && !cs.any Char.isUpper
      | "str.isupper" => cs.any Char.isUpper && !cs.any Char.isLower
      | _ => !cs.isEmpty && cs.all Char.isDigit
    pure (.bool r)
  | "str.replace" =>
    let some (Value.str old) := (a.pos[0]? : Option Value) | throw "replace expects strings"
    let some (Value.str new) := (a.pos[1]? : Option Value) | throw "replace expects strings"
    let cnt ← match a.get 2 "count" with
      | none => pure (-1 : Int)
      | some (.int i) => pure i
      | some v => throw s!"count must be an int, not {typeName v}"
    pure (.str (pyReplace s old new cnt))
  | _ => throw s!"{m} is not supported by HALean"

partial def applyFilter (ctx : Ctx) (n : String) (v : Value) (a : Args) : R Value := do
  tick
  let arg (i : Nat) (k : String) := a.get i k
  match n with
  | "float" => forgivingFloat v (arg 0 "default")
  | "int" => forgivingInt v (arg 0 "default") (arg 1 "base")
  | "bool" => forgivingBool v (arg 0 "default")
  | "is_number" => pure (.bool (← isNumber v))
  | "iif" => pure (iif v (arg 0 "if_true") (arg 1 "if_false") (arg 2 "if_none"))
  | "has_value" => pure (.bool (← hasValue ctx v))
  | "state_attr" => stateAttrFn ctx v ((arg 0 "name").getD .none)
  | "states" => callV ctx .allStates { pos := v :: a.pos, kw := a.kw }
  | "round" => forgivingRound v (arg 0 "precision") (arg 1 "method") (arg 2 "default")
  | "default" | "d" =>
    let dflt := (arg 0 "default_value").getD (.str "")
    let boolean := truthy ((arg 1 "boolean").getD (.bool false))
    match v with
    | .undef _ => pure dflt
    | v => if boolean && !truthy v then pure dflt else pure v
  | "lower" => do let s ← strOf v; pure (.str (strLower s))
  | "upper" => do let s ← strOf v; pure (.str (strUpper s))
  | "capitalize" => do let s ← strOf v; pure (.str (strCapitalize s))
  | "title" =>
    -- jinja's do_title capitalises words split on spaces, brackets and braces
    -- (`_word_beginning_split_re`; `\s` is `str.isspace`)
    do let s ← strOf v
       let isDelim := fun (c : Char) => isPyWs c || "-([{<".contains c
       if !isAsciiText s then return .str (jinjaTitleU isDelim s)
       let mut out := ""
       let mut start := true
       for c in s.toList do
         if isDelim c then out := out.push c; start := true
         else if start then out := out.push c.toUpper; start := false
         else out := out.push c.toLower
       pure (.str out)
  | "trim" => do
    let s ← strOf v
    let chars ← match arg 0 "chars" with
      | none | some .none => pure none
      | some (.str c) => pure (some c)
      | some x => throw s!"trim chars must be a string, not {typeName x}"
    pure (.str (pyStrip s chars true true))
  | "replace" => do
    let s ← strOf v
    let some old := arg 0 "old" | throw "replace needs old and new"
    let some new := arg 1 "new" | throw "replace needs old and new"
    let cnt ← match arg 2 "count" with
      | none | some .none => pure (-1 : Int)
      | some (.int i) => pure i
      | some x => throw s!"count must be an int, not {typeName x}"
    pure (.str (pyReplace s (← strOf old) (← strOf new) cnt))
  | "length" | "count" =>
    pure (.int (← lenV ctx v))
  | "first" =>
    match v with
    | .undef _ => undefErr v
    | _ => pure ((← iterV ctx v).head?.getD (.undef "No first item, sequence was empty."))
  | "last" =>
    match v with
    | .undef _ => undefErr v
    | .dict _ => throw "last on a dict is not supported by HALean"
    | .gen k _ => if isDictView k then pure ((← iterV ctx v).getLast?.getD (.undef "No last item, sequence was empty."))
                  else throw s!"'{k}' object is not reversible"
    | _ => pure ((← iterV ctx v).getLast?.getD (.undef "No last item, sequence was empty."))
  | "join" => do
    if (arg 1 "attribute").isSome then throw "join(attribute=...) is not supported by HALean"
    let sep ← strOf ((arg 0 "d").getD (.str ""))
    let items ← (← iterV ctx v).mapM strOf
    pure (.str (sep.intercalate items))
  | "list" => pure (.list (← iterVList ctx v))
  | "string" => pure (.str (← strOf v))
  | "abs" =>
    match v with
    | .int i => pure (.int i.natAbs)
    | .bool b => pure (.int (if b then 1 else 0))
    | .float f => pure (.float f.abs)
    | .timedelta us => pure (.timedelta us.natAbs)
    | .undef _ => undefErr v
    | v => throw s!"bad operand type for abs(): '{typeName v}'"
  | "sum" => do
    -- `sync_do_sum`: `sum(map(make_attrgetter(attribute), iterable), start)`
    a.checkStrict n ["attribute", "start"]
    let items ← iterV ctx v
    let items ← match arg 0 "attribute" with
      | none | some .none => pure items
      | some attr => items.mapM fun x => attrGet ctx x attr
    pySum ((arg 1 "start").getD (.int 0)) items
  | "as_timestamp" | "as_datetime" | "as_local" | "timestamp_local" | "timestamp_utc"
  | "timestamp_custom" | "today_at"
  | "as_timedelta" | "relative_time" | "time_since" | "time_until" | "timedelta_string" =>
    callV ctx (.func n none) { pos := v :: a.pos, kw := a.kw }
  | "reverse" =>
    match v with
    | .str s => pure (.str (String.ofList s.toList.reverse))
    | .undef _ => undefErr v
    -- `reversed(value)`, or for an iterator `list(value)` reversed
    | .gen k xs => if isDictView k then pure (.gen "dict_reverseiterator" xs.reverse) else pure (.list xs.reverse)
    | v => pure (.gen "list_reverseiterator" (← iterV ctx v).reverse)
  | "map" =>
    let items ← iterV ctx v
    match a.pos, (a.kw.find? (·.1 == "attribute")) with
    | [], some (_, attr) =>
      let dflt := (a.kw.find? (·.1 == "default")).map (·.2)
      let parts ← attrParts attr
      let out ← items.mapM fun x => attrPath ctx x parts dflt
      pure (.gen "generator" out)
    | (.str f) :: rest, _ =>
      let out ← items.mapM fun x => applyFilter ctx f x { pos := rest, kw := a.kw }
      pure (.gen "generator" out)
    | _, _ => throw "map needs a filter name or attribute="
  | "select" | "reject" =>
    let items ← iterV ctx v
    let keep ← items.filterM fun x => do
      let r ← match a.pos with
        | [] => pure (truthy x)
        | (.str tn) :: rest => applyTest ctx tn x rest
        | _ => throw s!"{n} needs a test name"
      pure (if n == "select" then r else !r)
    pure (.gen "generator" keep)
  | "selectattr" | "rejectattr" =>
    let items ← iterV ctx v
    let some attr := a.pos.head? | throw s!"{n} needs an attribute"
    let keep ← items.filterM fun x => do
      let val ← attrGet ctx x attr
      let r ← match a.pos.drop 1 with
        | [] => pure (truthy val)
        | (.str tn) :: rest => applyTest ctx tn val rest
        | _ => throw s!"{n} needs a test name"
      pure (if n == "selectattr" then r else !r)
    pure (.gen "generator" keep)
  -- collections (Jinja's do_sort, do_min, do_max, sync_do_unique; HA's expand)
  | "sort" => do
    a.checkStrict n ["reverse", "case_sensitive", "attribute"]
    doSort ctx (← iterVList ctx v) (truthy ((arg 0 "reverse").getD (.bool false)))
      (truthy ((arg 1 "case_sensitive").getD (.bool false))) ((arg 2 "attribute").getD .none)
  | "min" | "max" => do
    a.checkStrict n ["case_sensitive", "attribute"]
    minOrMax ctx (n == "max") (← iterV ctx v) (truthy ((arg 0 "case_sensitive").getD (.bool false)))
      ((arg 1 "attribute").getD .none)
  | "unique" => do
    a.checkStrict n ["case_sensitive", "attribute"]
    doUnique ctx (← iterV ctx v) (truthy ((arg 0 "case_sensitive").getD (.bool false)))
      ((arg 1 "attribute").getD .none)
  | "expand" => callV ctx (.func "expand" none) { pos := v :: a.pos, kw := a.kw }
  | _ => throw s!"filter '{n}' is not supported by HALean"

partial def applyTest (ctx : Ctx) (n : String) (v : Value) (args : List Value) : R Bool := do
  let a0 := args.headD .none
  if let .opaque w := v then
    if n != "defined" && n != "undefined" then throw s!"{w} values are not supported by HALean"
  match n with
  | "defined" => pure !(isUndef v)
  | "undefined" => pure (isUndef v)
  | "none" => pure (match v with | .none => true | _ => false)
  | "number" => pure v.num?.isSome
  | "string" => pure (match v with | .str _ => true | _ => false)
  | "boolean" => pure (match v with | .bool _ => true | _ => false)
  | "integer" => pure (match v with | .int _ => true | _ => false)
  | "float" => pure (match v with | .float _ => true | _ => false)
  | "mapping" => pure (match v with | .dict _ => true | _ => false)
  | "sequence" => pure (match v with | .list _ | .tuple _ | .str _ | .dict _ => true | _ => false)
  | "iterable" => pure (match v with | .list _ | .tuple _ | .str _ | .dict _ | .undef _ => true | _ => false)
  | "true" => pure (match v with | .bool true => true | _ => false)
  | "false" => pure (match v with | .bool false => true | _ => false)
  | "eq" | "equalto" | "==" => cmpOp ctx "==" v a0
  | "ne" | "!=" => cmpOp ctx "!=" v a0
  | "lt" | "<" | "lessthan" => cmpOp ctx "<" v a0
  | "le" | "<=" => cmpOp ctx "<=" v a0
  | "gt" | ">" | "greaterthan" => cmpOp ctx ">" v a0
  | "ge" | ">=" => cmpOp ctx ">=" v a0
  | "in" => containsV ctx a0 v
  | "divisibleby" => do pure (pyEq (← arith "%" v a0) (.int 0))
  | "even" => do pure (pyEq (← arith "%" v (.int 2)) (.int 0))
  | "odd" => do pure (pyEq (← arith "%" v (.int 2)) (.int 1))
  | "is_state" => isState ctx v a0
  | "is_state_attr" =>
    match (← callV ctx (.func "is_state_attr" none) { pos := v :: args, kw := [] }) with
    | .bool b => pure b
    | _ => pure false
  | "has_value" => hasValue ctx v
  | "is_number" => isNumber v
  | "datetime" => pure (match v with | .datetime .. => true | _ => false)
  | _ => throw s!"test '{n}' is not supported by HALean"

/-- `jinja2.filters.make_attrgetter`: dotted path, digit parts as indexes,
each step through the sandboxed `getitem`. -/
partial def attrGet (ctx : Ctx) (x : Value) (attr : Value) : R Value := do
  attrPath ctx x (← attrParts attr)

partial def isUndef (v : Value) : Bool :=
  match v with | .undef _ => true | _ => false

partial def emitOut (s : String) : R Unit := do
  let st ← get
  let out := st.out ++ s
  if out.length > MAX_TEMPLATE_OUTPUT then
    throw s!"Template output exceeded maximum size of {MAX_TEMPLATE_OUTPUT} characters"
  set { st with out }

/-- Render nodes. `vars` is the current scope; returns the updated scope (set
statements) and the control signal. -/
partial def renderNodes (ctx : Ctx) (nodes : List Node) : R (Ctx × Signal) := do
  let mut ctx := ctx
  for n in nodes do
    match n with
    | .text t => emitOut t
    | .output e => emitOut (← strOf (← eval ctx e))
    | .ifs branches el =>
      let mut taken := false
      for (c, body) in branches do
        let cv ← eval ctx c
        if let .opaque w := cv then throw s!"{w} values are not supported by HALean"
        if truthy cv then
          let (ctx', sig) ← renderNodes ctx body
          ctx := ctx'
          if sig != .normal then return (ctx, sig)
          taken := true
          break
      if !taken then
        let (ctx', sig) ← renderNodes ctx el
        ctx := ctx'
        if sig != .normal then return (ctx, sig)
    | .set ts e =>
      let v ← eval ctx e
      ctx := { ctx with vars := (← bindTargets ts v) ++ ctx.vars }
    | .setAttr obj attr e =>
      let v ← eval ctx e
      match ctx.vars.find? (·.1 == obj) with
      | some (_, .ns id) =>
        modify fun s => { s with heap := s.heap.modify id fun fs => (attr, v) :: fs.filter (·.1 != attr) }
      | _ => throw s!"can only assign attributes of a namespace ('{obj}')"
    | .brk => return (ctx, .brk)
    | .cont => return (ctx, .cont)
    | .for ts it flt body el =>
      let items ← iterV ctx (← eval ctx it)
      -- `for x in xs if cond`: filter first, so `loop` counts filtered items
      let mut kept : Array (Value × List (String × Value)) := #[]
      for x in items do
        tick
        let b ← bindTargets ts x
        match flt with
        | none => kept := kept.push (x, b)
        | some f =>
          if truthy (← eval { ctx with vars := b ++ ctx.vars } f) then kept := kept.push (x, b)
      let len := kept.size
      -- `{% else %}` runs unless an iteration reached the end of the body
      -- (Jinja resets its indicator there, so `continue`/`break` skip it)
      let mut completed := false
      for h : i in [0:len] do
        tick
        let (_, b) := kept[i]
        let loop : Value := .dict [
          (.str "index", .int (i + 1)), (.str "index0", .int i),
          (.str "revindex", .int (len - i)), (.str "revindex0", .int (len - i - 1)),
          (.str "first", .bool (i == 0)), (.str "last", .bool (i + 1 == len)),
          (.str "length", .int len),
          (.str "previtem", if i == 0 then .undef "there is no previous item" else (kept[i - 1]!).1),
          (.str "nextitem", if i + 1 == len then .undef "there is no next item" else (kept[i + 1]!).1),
          (.str "depth", .int 1), (.str "depth0", .int 0),
          (.str "cycle", .func "loop.cycle" (some (.int i))),
          (.str "changed", .opaque "loop.changed")]
        -- each iteration starts from the outer scope (Jinja's loop scoping)
        let (_, sig) ← renderNodes { ctx with vars := b ++ ("loop", loop) :: ctx.vars } body
        if sig == .normal then completed := true
        if sig == .brk then break
      if !completed then
        let (_, sig) ← renderNodes ctx el
        if sig != .normal then return (ctx, sig)
  return (ctx, .normal)

partial def bindTargets (ts : List String) (v : Value) : R (List (String × Value)) := do
  match ts with
  | [t] => pure [(t, v)]
  | _ =>
    let xs ← iterV {states := []} v
    if xs.length != ts.length then
      throw s!"cannot unpack {xs.length} values into {ts.length} names"
    pure (ts.zip xs)
end

/-! ## Load-time check -/

partial def exprNames : Expr → List String × List String × List String
  -- (names, filters, tests)
  | .lit _ => ([], [], [])
  | .name n => ([n], [], [])
  | .list xs | .tuple xs => cat (xs.map exprNames)
  | .dict kvs => cat (kvs.flatMap fun (k, v) => [exprNames k, exprNames v])
  | .getattr e _ | .neg e | .pos e | .not e => exprNames e
  | .getitem a b | .binop _ a b | .concat a b | .and a b | .or a b => cat [exprNames a, exprNames b]
  | .slice e a b c => cat (exprNames e :: ([a, b, c].filterMap id).map exprNames)
  | .call f args kw => cat (exprNames f :: args.map exprNames ++ kw.map (exprNames ·.2))
  | .filter e n args kw =>
    let (ns, fs, ts) := cat (exprNames e :: args.map exprNames ++ kw.map (exprNames ·.2))
    -- the filter/test a higher-order filter applies is named by a string
    let lit (i : Nat) : String := match args[i]? with
      | some (.lit (.str x)) => x
      | some _ => "<computed name>"
      | none => ""
    let extra : List String × List String := match n with
      | "map" => if args.isEmpty then ([], []) else ([lit 0], [])
      | "select" | "reject" => if args.isEmpty then ([], []) else ([], [lit 0])
      | "selectattr" | "rejectattr" => if args.length < 2 then ([], []) else ([], [lit 1])
      | _ => ([], [])
    (ns, n :: extra.1 ++ fs, extra.2 ++ ts)
  | .test e n args _ =>
    let (ns, fs, ts) := cat (exprNames e :: args.map exprNames)
    (ns, fs, n :: ts)
  | .compare a rest => cat (exprNames a :: rest.map (exprNames ·.2))
  | .cond c a b => cat ([exprNames c, exprNames a] ++ (b.map exprNames).toList)
where
  cat (xs : List (List String × List String × List String)) : List String × List String × List String :=
    (xs.flatMap (·.1), xs.flatMap (·.2.1), xs.flatMap (·.2.2))

partial def nodeNames : Node → (List String × List String × List String) × List String
  -- (used, bound)
  | .text _ => (([], [], []), [])
  | .output e => (exprNames e, [])
  | .ifs bs el =>
    let parts := bs.flatMap (fun (c, body) => (exprNames c, []) :: body.map nodeNames) ++ el.map nodeNames
    merge parts
  | .for ts it f body el =>
    let parts := (exprNames it, ts ++ ["loop"]) :: ((f.map fun f => (exprNames f, [])).toList ++ body.map nodeNames ++ el.map nodeNames)
    merge parts
  | .set ts e => (exprNames e, ts)
  | .setAttr o _ e => let (ns, fs, tss) := exprNames e; ((o :: ns, fs, tss), [])
  | .brk | .cont => (([], [], []), [])
where
  merge (ps : List ((List String × List String × List String) × List String)) :=
    ((ps.flatMap (·.1.1), ps.flatMap (·.1.2.1), ps.flatMap (·.1.2.2)), ps.flatMap (·.2))

/-- Reject templates that use names, filters or tests HALean does not
implement. `vars` are the variables the caller passes (e.g. `trigger`). -/
def check (t : Tmpl) (vars : List String) (allowTime : Bool := true) : Except String Unit := do
  let parts := t.nodes.map nodeNames
  let used := parts.flatMap (·.1.1)
  let filters := parts.flatMap (·.1.2.1)
  let tests := parts.flatMap (·.1.2.2)
  let bound := parts.flatMap (·.2)
  if !allowTime then
    for n in used ++ filters do
      if TIME_NAMES.contains n then
        throw s!"'{n}' in a trigger template is not supported by HALean yet (HA re-renders it on a timer)"
  for n in used do
    if !(GLOBALS.contains n || vars.contains n || bound.contains n
         || ["true", "false", "none", "True", "False", "None"].contains n) then
      throw s!"template uses '{n}', which HALean does not support"
  for f in filters do
    if !FILTERS.contains f then throw s!"template filter '{f}' is not supported by HALean"
  for x in tests do
    if !TESTS.contains x then throw s!"template test '{x}' is not supported by HALean"

/-! ## Results -/

/-- `_IS_NUMERIC = ^[+-]?(?!0\d)\d*(?:\.\d*)?$` -/
def isNumericStr (s : String) : Bool :=
  let cs := s.toList
  let cs := match cs with | '+' :: r | '-' :: r => r | r => r
  let noLeadingZero := match cs with | '0' :: d :: _ => !d.isDigit | _ => true
  let ip := cs.takeWhile Char.isDigit
  let rest := cs.drop ip.length
  let ok := match rest with
    | [] => true
    | '.' :: fs => fs.all Char.isDigit
    | _ => false
  noLeadingZero && ok

/-! ### `ast.literal_eval` -/

inductive LTok where
  | num (v : Value) | cplx | str (s : String) | name (n : String) | op (c : Char)
  deriving Inhabited

/-- Tokenize a Python literal. `none` = SyntaxError. -/
partial def litLex (cs : List Char) (depth : Nat) (acc : Array LTok) : Option (List LTok) :=
  match cs with
  | [] => if depth == 0 then some acc.toList else none
  | c :: rest =>
    if c == ' ' || c == '\t' || c == '\x0c' then litLex rest depth acc
    else if c == '\n' || c == '\r' then
      if depth > 0 || (rest.all fun x => x == '\n' || x == '\r' || x == ' ' || x == '\t') then litLex rest depth acc
      else none
    else if c == '#' then litLex (cs.dropWhile (· != '\n')) depth acc
    else if "([{".contains c then litLex rest (depth + 1) (acc.push (.op c))
    else if ")]}".contains c then (if depth == 0 then none else litLex rest (depth - 1) (acc.push (.op c)))
    else if ",:+-".contains c then litLex rest depth (acc.push (.op c))
    else if c.isDigit || (c == '.' && (rest.headD ' ').isDigit) then
      let word := cs.takeWhile fun x => x.isAlphanum || x == '_' || x == '.'
      -- exponent signs: 1e-5
      let rec grab (w : List Char) (r : List Char) : List Char × List Char :=
        match r with
        | s :: r' => if (s == '+' || s == '-') && (w.getLast?.map (fun x => x == 'e' || x == 'E')).getD false
                       && !(w.take 2 == ['0', 'x'] || w.take 2 == ['0', 'X']) then
                       let more := r'.takeWhile fun x => x.isAlphanum || x == '_' || x == '.'
                       grab (w ++ [s] ++ more) (r'.drop more.length)
                     else (w, r)
        | [] => (w, r)
      let (word, rest') := grab word (cs.drop word.length)
      let w := String.ofList word
      let lw := w.toLower
      if lw.endsWith "j" then litLex rest' depth (acc.push .cplx)
      else if lw.startsWith "0x" || lw.startsWith "0o" || lw.startsWith "0b" then
        let base := if lw.startsWith "0x" then 16 else if lw.startsWith "0o" then 8 else 2
        let ds := (lw.dropS 2).replace "_" ""
        let dv (ch : Char) : Option Nat :=
          if ch.isDigit then some (ch.toNat - '0'.toNat)
          else if 'a' ≤ ch && ch ≤ 'f' then some (ch.toNat - 'a'.toNat + 10) else none
        if ds.isEmpty then none else
        match ds.toList.foldlM (fun (n : Nat) ch => do
            let d ← dv ch
            if d ≥ base then none else some (n * base + d)) 0 with
        | some n => litLex rest' depth (acc.push (.num (.int n)))
        | none => none
      else if w.contains '.' || lw.contains 'e' then
        match parseFloatStr w with
        | some f => litLex rest' depth (acc.push (.num (.float f)))
        | none => none
      else
        -- decimal int: no leading zeros unless all zeros
        let d := w.replace "_" ""
        if d.length > 1 && d.startsWith "0" && !d.all (· == '0') then none
        else match parseIntStr w with
          | some i => litLex rest' depth (acc.push (.num (.int i)))
          | none => none
    else if c.isAlpha || c == '_' then
      let word := cs.takeWhile fun x => x.isAlphanum || x == '_'
      let rest' := cs.drop word.length
      let w := String.ofList word
      match rest' with
      | q :: _ =>
        if (q == '\'' || q == '"') && ["r", "u", "R", "U", "b", "B", "br", "rb", "f", "F", "rf", "fr"].contains w then
          if w.toLower.contains 'u' || w.toLower == "r" then
            match litString rest' (w.toLower.contains 'r') with
            | some (s, r) => litLex r depth (acc.push (.str s))
            | none => none
          else none  -- bytes / f-strings: not a str literal HALean models
        else litLex rest' depth (acc.push (.name w))
      | [] => litLex rest' depth (acc.push (.name w))
    else if c == '\'' || c == '"' then
      match litString cs false with
      | some (s, r) => litLex r depth (acc.push (.str s))
      | none => none
    else none
where
  litString (cs : List Char) (raw : Bool) : Option (String × List Char) := do
    let q ← cs.head?
    let triple := cs.take 3 == [q, q, q]
    let body := if triple then cs.drop 3 else cs.drop 1
    let rec scan (xs : List Char) (out : Array Char) : Option (List Char × List Char) :=
      match xs with
      | [] => none
      | '\\' :: x :: r => scan r (out.push '\\' |>.push x)
      | x :: r =>
        if triple then
          if xs.take 3 == [q, q, q] then some (out.toList, xs.drop 3) else scan r (out.push x)
        else if x == q then some (out.toList, r)
        else if x == '\n' then none
        else scan r (out.push x)
    let (raw', r) ← scan body #[]
    let s ← if raw then some (String.ofList raw') else (unescape raw').toOption
    return (s, r)

/-- Whether a literal can be a dict key or set member (`hash()` succeeds):
not a list, dict or set, nor a tuple holding one. -/
partial def litHashable : Value → Bool
  | .list _ | .dict _ | .opaque "set" => false
  | .tuple xs => xs.all litHashable
  | _ => true

mutual
/-- Parse a token list as one literal. -/
partial def litParse (ts : List LTok) : Option (Value × List LTok) := do
  match ts with
  | .op '-' :: rest | .op '+' :: rest =>
    let neg := match ts with | .op '-' :: _ => true | _ => false
    match rest with
    | .num v :: r =>
      let v' ← match v, neg with
        | .int i, true => some (Value.int (-i))
        | .float f, true => some (Value.float (-f))
        | v, false => some v
        | _, _ => none
      complexTail v' r
    | .cplx :: r => some (.opaque "complex", r)
    | _ => do
      -- `-(1)`: parentheses make no node, so this is `UnaryOp(Constant)`
      -- too; `--1` and `-(-1)` nest a UnaryOp, which `literal_eval` refuses
      let inner := rest.dropWhile fun t => match t with | .op '(' => true | _ => false
      match inner with
      | .op '-' :: _ | .op '+' :: _ => none
      | _ => pure ()
      let (v, r) ← litParse rest
      match v, neg with
      | .int i, true => complexTail (.int (-i)) r
      | .float f, true => complexTail (.float (-f)) r
      | .int _, false | .float _, false => complexTail v r
      | .opaque "complex", _ => some (v, r)
      | _, _ => none
  | .num v :: r => complexTail v r
  | .cplx :: r => some (.opaque "complex", r)
  | .str s :: r =>
    -- adjacent literals concatenate
    let rec more (acc : String) : List LTok → String × List LTok
      | .str t :: r => more (acc ++ t) r
      | r => (acc, r)
    let (s, r) := more s r
    some (.str s, r)
  | .name "True" :: r => some (.bool true, r)
  | .name "False" :: r => some (.bool false, r)
  | .name "None" :: r => some (.none, r)
  | .op '[' :: r => do
    let (xs, r) ← litItems r ']' #[]
    some (.list xs, r)
  | .op '(' :: .op ')' :: r => some (.tuple [], r)
  | .op '(' :: r => do
    let (first, r1) ← litParse r
    match r1 with
    | .op ')' :: r2 => some (first, r2)
    | .op ',' :: r2 => do
      let (xs, r3) ← litItems r2 ')' #[]
      some (.tuple (first :: xs), r3)
    | _ => none
  | .op '{' :: .op '}' :: r => some (.dict [], r)
  | .op '{' :: r => do
    let (k, r1) ← litParse r
    match r1 with
    | .op ':' :: r2 => do
      let (v, r3) ← litParse r2
      let rec kvs (acc : Array (Value × Value)) : List LTok → Option (List (Value × Value) × List LTok)
        | .op '}' :: r => some (acc.toList, r)
        | .op ',' :: .op '}' :: r => some (acc.toList, r)
        | .op ',' :: r => do
          let (k, r1) ← litParse r
          let .op ':' :: r2 := r1 | none
          let (v, r3) ← litParse r2
          kvs (acc.push (k, v)) r3
        | _ => none
      let (rest, r4) ← kvs #[(k, v)] r3
      -- `dict` semantics: keys hashable, an equal key keeps its first
      -- spelling and takes the last value (`{1: 'a', 1.0: 'b'}` is `{1: 'b'}`)
      if !rest.all (litHashable ·.1) then none
      let merged := rest.foldl (fun (acc : Array (Value × Value)) (k, v) =>
        match acc.findIdx? (fun (k', _) => pyEq k' k) with
        | some i => acc.modify i fun (k', _) => (k', v)
        | none => acc.push (k, v)) #[]
      some (.dict merged.toList, r4)
    | _ => do
      -- a set: HALean hands it on as a list
      let (xs, r2) ← match r1 with
        | .op '}' :: r => some ([], r)
        | .op ',' :: r => litItems r '}' #[]
        | _ => none
      if !(k :: xs).all litHashable then none
      -- a set: HA hands on a `set`, which HALean does not model
      some (.opaque "set", r2)
  | _ => none
where
  complexTail (v : Value) (r : List LTok) : Option (Value × List LTok) :=
    match r with
    | .op '+' :: .cplx :: r' | .op '-' :: .cplx :: r' => some (.opaque "complex", r')
    | _ => some (v, r)

/-- Items of a bracketed literal after its first element (or from the start):
`x, y, z]` with an optional trailing comma. -/
partial def litItems (r : List LTok) (close : Char) (acc : Array Value) :
    Option (List Value × List LTok) :=
  match r with
  | .op c :: r' =>
    if c == close then some (acc.toList, r')
    else if ")]}".contains c then none
    else litElem r close acc
  | _ => litElem r close acc

partial def litElem (r : List LTok) (close : Char) (acc : Array Value) :
    Option (List Value × List LTok) := do
  let (v, r1) ← litParse r
  let acc := acc.push v
  match r1 with
  | .op ',' :: r2 => litItems r2 close acc
  | .op c :: r2 => if c == close then some (acc.toList, r2) else none
  | _ => none
end

partial def litTupleRest (acc : Array Value) : List LTok → Option (List Value)
  | [] => some acc.toList
  | [.op ','] => some acc.toList
  | .op ',' :: r => do
    let (x, r') ← litParse r
    litTupleRest (acc.push x) r'
  | _ => none

/-- `ast.literal_eval`: `none` = it raised. A bare `1, 2` is a tuple. -/
def literalEval (s : String) : Option Value := do
  let s := String.ofList (s.toList.dropWhile fun c => c == ' ' || c == '\t')
  let toks ← litLex s.toList 0 #[]
  let (v, rest) ← litParse toks
  match rest with
  | [] => some v
  | .op ',' :: _ =>
    -- top-level tuple without parentheses
    let xs ← litTupleRest #[v] rest
    some (.tuple xs)
  | _ => none

def isComplexOrStr : Value → Bool
  | .opaque "complex" => true
  | .str _ => true
  | _ => false

/-- `_IS_NUMERIC.match`: Python's `\d` matches the decimal digits of every
script, so non-ASCII digits are checked as `1` (never the `0` of
`(?!0\d)`). -/
def isNumericText (s : String) : Bool :=
  isNumericStr (String.ofList (s.toList.map fun c =>
    if c.toNat ≥ 128 && (ndDigit? c).isSome then '1' else c))

/-- `_parse_result` (fast numeric path + `_cached_parse_result`). -/
def parseResult (r : String) : Value :=
  let fast : Option Value :=
    if isNumericText r then
      if r.contains '.' then (pyFloatStr r).map Value.float
      else (pyIntStr r).map Value.int
    else none
  match fast with
  | some v => v
  | none =>
    match literalEval r with
    | none => .str r
    | some v =>
      if isComplexOrStr v then .str r
      else match v with
        | .int _ | .float _ => if isNumericText r then v else .str r
        | v => v

/-- Render to the stripped output string (`render_with_context` + `.strip()`). -/
def renderString (t : Tmpl) (ctx : Ctx) : Except String String :=
  if t.isStatic then .ok t.src else
  match ((renderNodes ctx t.nodes).run {}).run with
  | (.ok _, st) => .ok (pyStrip st.out none true true)
  | (.error e, _) => .error e

/-- `Template.async_render_to_info`: the result and what the render read. -/
def renderWithInfo (t : Tmpl) (ctx : Ctx) (parse : Bool := true) : Except String Value × RInfo :=
  if t.isStatic then (.ok (if parse then parseResult t.src else .str t.src), { isStatic := true }) else
  match ((renderNodes ctx t.nodes).run {}).run with
  | (.ok _, st) =>
    let out := pyStrip st.out none true true
    (.ok (if parse then parseResult out else .str out), st.info)
  | (.error e, st) => (.error e, { st.info with exception := true })

/-- `Template.async_render(variables, parse_result)` -/
def render (t : Tmpl) (ctx : Ctx) (parse : Bool := true) : Except String Value :=
  if t.isStatic then .ok (if parse then parseResult t.src else .str t.src) else do
  let s ← renderString t ctx
  return if parse then parseResult s else .str s

end HALean.Template
