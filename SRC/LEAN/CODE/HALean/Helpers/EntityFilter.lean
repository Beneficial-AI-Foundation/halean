/-
  `homeassistant/helpers/entityfilter.py`: include/exclude of entities by id,
  domain and glob, and the filter functions generated from them.

  Globs are compiled as upstream does (`_convert_globs_to_pattern`): one regex
  per glob joined with `|`, which matches an id exactly when some glob does
  (every alternative is anchored with `\z`). A glob pattern is `none` when
  there were no globs (or `None`), and then it never matches; a pattern that
  exists is truthy.

  The generated functions call `split_entity_id(entity_id)[0]`, which raises
  `ValueError` for an id with no domain or no object id. `Option Bool` has
  `none` for that exception, and `or`/`and` short circuit exactly where
  Python's do, so an id found in an entity set never reaches the split.
  Nothing else raises.

  Left out: the `probatio` schemas (`BASE_FILTER_SCHEMA`, `FILTER_SCHEMA`,
  `INCLUDE_EXCLUDE_FILTER_SCHEMA`: validation, not filtering) and
  `lru_cache`, which memoizes pure functions.
-/
import CODE.HALean.Core.State
import CODE.HALean.Helpers.Fnmatch

namespace HALean.Helpers.EntityFilter
open HALean.Core HALean.Helpers.Fnmatch

/-- A compiled glob list: `re.Pattern` of `(?:p1|p2|...)`. -/
abbrev Pat := List (List Tok)

/-- `_convert_globs_to_pattern`. (`set(globs)` only drops duplicates; the
translations are never empty strings, so none is filtered out.) -/
def convertGlobs : Option (List String) → Option Pat
  | none => none
  | some [] => none
  | some gs => some (gs.map fun g => translate g.toList)

/-- `bool(pat and pat.match(entity_id))` -/
def patMatches (p : Option Pat) (entityId : String) : Bool :=
  match p with
  | none => false
  | some ts => ts.any fun t => matchToks t entityId.toList

/-- `bool(pat)`: a pattern object exists. -/
def hasPat (p : Option Pat) : Bool := p.isSome

/-- `split_entity_id(entity_id)[0]` (`none` is the `ValueError`). -/
def domainOf (entityId : String) : Option String := (splitEntityId entityId).map (·.1)

/-- `split_entity_id(entity_id)[0] in domains` -/
def domainIn (domains : List String) (entityId : String) : Option Bool :=
  (domainOf entityId).map fun d => domains.contains d

/-- The six sets and patterns `_generate_filter_from_sets_and_pattern_lists` takes. -/
structure Sets where
  includeD : List String
  includeE : List String
  excludeD : List String
  excludeE : List String
  includeEG : Option Pat
  excludeEG : Option Pat

def Sets.haveExclude (s : Sets) : Bool :=
  !s.excludeE.isEmpty || !s.excludeD.isEmpty || hasPat s.excludeEG

def Sets.haveInclude (s : Sets) : Bool :=
  !s.includeE.isEmpty || !s.includeD.isEmpty || hasPat s.includeEG

/-- `_generate_filter_from_sets_and_pattern_lists(...)(entity_id)`. -/
def Sets.filter (s : Sets) (entityId : String) : Option Bool :=
  let inE := s.includeE.contains entityId
  let exE := s.excludeE.contains entityId
  if !s.haveInclude && !s.haveExclude then
    -- Case 1: `bool`
    some (!entityId.isEmpty)
  else if s.haveInclude && !s.haveExclude then
    -- Case 2
    if inE then some true else
      (domainIn s.includeD entityId).map fun d => d || patMatches s.includeEG entityId
  else if !s.haveInclude && s.haveExclude then
    -- Case 3
    if exE then some false else
      (domainIn s.excludeD entityId).map fun d => !(d || patMatches s.excludeEG entityId)
  else if !s.includeD.isEmpty || hasPat s.includeEG then
    -- Case 4
    if inE then some true
    else if exE then some false
    else if patMatches s.includeEG entityId then some true
    else (domainIn s.includeD entityId).map fun d => d && !patMatches s.excludeEG entityId
  else if !s.excludeD.isEmpty || hasPat s.excludeEG then
    -- Case 5
    (domainIn s.excludeD entityId).map fun d =>
      if d || patMatches s.excludeEG entityId then inE else !exE
  else
    -- Case 6
    some inE

/-! ## `EntityFilter` -/

/-- The filter config: `dict[str, list[str]]` with the six keys. -/
structure Config where
  includeDomains : List String := []
  includeEntityGlobs : List String := []
  includeEntities : List String := []
  excludeDomains : List String := []
  excludeEntityGlobs : List String := []
  excludeEntities : List String := []

/-- `EntityFilter.__init__`: the sets and patterns it builds. -/
def Config.sets (c : Config) : Sets where
  includeD := c.includeDomains
  includeE := c.includeEntities
  excludeD := c.excludeDomains
  excludeE := c.excludeEntities
  includeEG := convertGlobs (some c.includeEntityGlobs)
  excludeEG := convertGlobs (some c.excludeEntityGlobs)

/-- `self.empty_filter`: every list is empty. -/
def Config.emptyFilter (c : Config) : Bool :=
  c.includeDomains.length + c.includeEntityGlobs.length + c.includeEntities.length +
    c.excludeDomains.length + c.excludeEntityGlobs.length + c.excludeEntities.length == 0

/-- `EntityFilter.explicitly_included` -/
def Config.explicitlyIncluded (c : Config) (entityId : String) : Bool :=
  c.sets.includeE.contains entityId || patMatches c.sets.includeEG entityId

/-- `EntityFilter.explicitly_excluded` -/
def Config.explicitlyExcluded (c : Config) (entityId : String) : Bool :=
  c.sets.excludeE.contains entityId || patMatches c.sets.excludeEG entityId

/-- `EntityFilter.__call__` / `get_filter()(entity_id)` -/
def Config.filter (c : Config) (entityId : String) : Option Bool := c.sets.filter entityId

/-- `generate_filter(...)(entity_id)` -/
def generateFilter (includeDomains includeEntities excludeDomains excludeEntities : List String)
    (includeEntityGlobs excludeEntityGlobs : Option (List String) := none) : Sets where
  includeD := includeDomains
  includeE := includeEntities
  excludeD := excludeDomains
  excludeE := excludeEntities
  includeEG := convertGlobs includeEntityGlobs
  excludeEG := convertGlobs excludeEntityGlobs

/-- One side of `INCLUDE_EXCLUDE_FILTER_SCHEMA`'s output. -/
structure Side where
  domains : List String := []
  entityGlobs : List String := []
  entities : List String := []

/-- `convert_include_exclude_filter`: the nested config as a flat one. -/
def convertIncludeExcludeFilter (inc exc : Side) : Config where
  includeDomains := inc.domains
  includeEntityGlobs := inc.entityGlobs
  includeEntities := inc.entities
  excludeDomains := exc.domains
  excludeEntityGlobs := exc.entityGlobs
  excludeEntities := exc.entities

end HALean.Helpers.EntityFilter
