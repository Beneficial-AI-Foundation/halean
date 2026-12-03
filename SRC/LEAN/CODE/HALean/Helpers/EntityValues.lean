/-
  `homeassistant/helpers/entity_values.py`: `EntityValues`, per-entity config
  looked up by exact entity id, by domain and by glob.

  A config value is `dict[str, str]`, modelled as an insertion-ordered
  association list `Dict`; `dict.update` is `Dict.update` (an existing key
  keeps its position and gets the new value). The three tables are likewise
  association lists with unique keys, as dicts are, and may each be `None`.

  The glob table is keyed by the *compiled pattern*: `{re.compile(
  fnmatch.translate(key)): value for ...}`, so two globs whose translations
  are the same regex collapse into one entry that sits where the first one
  was and carries the last one's value. `Tok` lists are equal exactly when
  the regex strings are (checked against Python 3.14 on random globs).

  `lru_cache` on `get` only memoizes. A `ValueError` from `split_entity_id`
  is `none`.
-/
import CODE.HALean.Core.State
import CODE.HALean.Helpers.Fnmatch

namespace HALean.Helpers.EntityValues
open HALean.Core HALean.Helpers.Fnmatch

/-- A `dict[str, str]` in insertion order. -/
abbrev Dict := List (String × String)

/-- `d.get(k)` -/
def Dict.get? (d : Dict) (k : String) : Option String := (d.find? (·.1 == k)).map (·.2)

/-- `d[k] = v` on an insertion-ordered dict with unique keys: an existing key keeps
its place and takes the new value, a new key goes last. -/
def setAssoc {κ α : Type} [BEq κ] : List (κ × α) → κ → α → List (κ × α)
  | [], k, v => [(k, v)]
  | p :: rest, k, v => if p.1 == k then (k, v) :: rest else p :: setAssoc rest k v

/-- `d[k] = v` -/
def Dict.set (d : Dict) (k v : String) : Dict := setAssoc d k v

/-- `d.update(u)` -/
def Dict.update (d u : Dict) : Dict := u.foldl (fun acc p => acc.set p.1 p.2) d

/-- A table of `dict[str, dict[str, str]]`. -/
abbrev Table := List (String × Dict)

def Table.get? (t : Table) (k : String) : Option Dict := (t.find? (·.1 == k)).map (·.2)

/-- The compiled glob table: patterns (as `fnmatch.translate` tokens) with their values. -/
abbrev GlobTable := List (List Tok × Dict)

/-- `{re.compile(fnmatch.translate(key)): value for key, value in glob.items()}`: a
dict comprehension, so a repeated pattern keeps its first position and takes its last value. -/
def compileGlobs (glob : Table) : GlobTable :=
  glob.foldl (fun acc p => setAssoc acc (translate p.1.toList) p.2) []

structure EntityValues where
  exact : Option Table := none
  domain : Option Table := none
  glob : Option GlobTable := none

/-- `EntityValues.__init__` -/
def EntityValues.mk' (exact domain glob : Option Table) : EntityValues where
  exact := exact
  domain := domain
  glob := glob.map compileGlobs

/-- `if values is not None: result.update(values)` -/
def Dict.updateOpt (r : Dict) : Option Dict → Dict
  | some v => r.update v
  | none => r

/-- `for pattern, values in self._glob.items(): if pattern.match(entity_id): result.update(values)`
(nothing when there is no glob table). -/
def applyGlobs (entityId : List Char) (r : Dict) : Option GlobTable → Dict
  | some gs => gs.foldl (fun acc p => if matchToks p.1 entityId then acc.update p.2 else acc) r
  | none => r

/-- `EntityValues.get(entity_id)`: the domain's values, then those of every glob that
matches (in table order), then the entity's own, each overriding the last. -/
def EntityValues.get (ev : EntityValues) (entityId : String) : Option Dict :=
  (splitEntityId entityId).map fun (domain, _) =>
    Dict.updateOpt
      (applyGlobs entityId.toList (Dict.updateOpt [] (ev.domain.bind (·.get? domain))) ev.glob)
      (ev.exact.bind (·.get? entityId))

end HALean.Helpers.EntityValues
