/-
  The dependency graph of HALean's specs, from the elaborated proofs.

    cd SRC/LEAN && lake env lean --run ../TOOLS/SpecGraph.lean > SPEC/dependencies.json

  There is an edge `A → B` when the proof of spec A uses the proof of spec B,
  directly or through helper lemmas that are not themselves spec proofs.

  A spec's proof `HALeanProofs.x : HALeanSpec.x` is usually a one-line wrapper
  around the theorem that was in the repository before the specs existed (for
  example `HALean.Automation.runs_bounded`). Such a theorem counts as the same
  spec's proof only when its statement *is* the spec: its type is the constant
  `HALeanSpec.x`, or it is named by the wrapper and its type is the body of
  `HALeanSpec.x`. A lemma that a wrapper merely uses for one conjunct is a
  helper: two specs that share it do not depend on each other.

  Output: one JSON object, spec name ↦ the specs its proof uses.
-/
import Lean
open Lean

/-- Root module of the proofs, the spec namespace, and the namespaces that belong to this project. -/
def proofRoot : Name := `PROOF.HALeanProofs
def specNs : Name := `HALeanSpec
def ourRoots : List Name := [`HALeanSpec, `HALeanProofs, `HALean]

def ours (n : Name) : Bool := ourRoots.any (·.isPrefixOf n)

/-- spec name ↦ proof name: the wrapper `HALeanProofs.x : HALeanSpec.x`. -/
def specProofs (env : Environment) : Std.HashMap Name Name := Id.run do
  let mut m := {}
  for (n, ci) in env.constants.toList do
    if let .thmInfo t := ci then
      if let .const s _ := t.type then
        if specNs.isPrefixOf s && (`HALeanProofs).isPrefixOf n then m := m.insert s n
  return m

/-- Every theorem of ours whose type is the spec constant itself. -/
def typedBySpec (env : Environment) (proofOf : Std.HashMap Name Name) : Std.HashMap Name Name := Id.run do
  let mut m := {}
  for (n, ci) in env.constants.toList do
    if let .thmInfo t := ci then
      if let .const s _ := t.type then
        if proofOf.contains s && ours n then m := m.insert n s
  return m

/-- The statement of a spec: the body of `def HALeanSpec.x : Prop`. -/
def statement? (env : Environment) (s : Name) : Option Expr :=
  (env.find? s).bind (·.value? (allowOpaque := true))

def isStatement (env : Environment) (s c : Name) : Bool :=
  match env.find? c, statement? env s with
  | some ci, some st => ci.type.consumeMData == st.consumeMData
  | _, _ => false

/-- The theorems of ours that a constant's value names directly. -/
def directTheorems (env : Environment) (n : Name) : List Name :=
  match env.find? n with
  | some ci => (ci.value? (allowOpaque := true)).map (·.getUsedConstants.toList) |>.getD []
      |>.filter fun c => ours c && (env.find? c matches some (.thmInfo _))
  | none => []

/-- Every constant that counts as the proof of a spec: its wrapper, the theorems typed by the spec
constant, and the theorems the wrapper names whose statement is the spec's statement. -/
def proofConsts (env : Environment) (proofOf : Std.HashMap Name Name) : Std.HashMap Name Name :=
  proofOf.fold (init := typedBySpec env proofOf) fun acc s p =>
    (directTheorems env p).foldl
      (fun acc c => if acc.contains c || !isStatement env s c then acc else acc.insert c s)
      (acc.insert p s)

/-- The specs whose proofs the proof of `spec` uses, looking through helpers that are not spec proofs. -/
partial def usedSpecs (env : Environment) (specOf : Std.HashMap Name Name) (spec start : Name) : Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := [start]
  let mut out := #[]
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c || !ours c then continue
    seen := seen.insert c
    match specOf.get? c with
    | some s =>
      if s != spec then
        if !out.contains s then out := out.push s   -- another spec's proof: an edge, stop here
        continue
    | none => pure ()
    if let some ci := env.find? c then             -- a helper, or this spec's own proof: look inside
      -- its value only: a statement (a type) is not a use of a proof
      let v := (ci.value? (allowOpaque := true)).map (·.getUsedConstants.toList) |>.getD []
      todo := v ++ todo
  return out

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := proofRoot }] {} 0
  let proofOf := specProofs env
  let specOf := proofConsts env proofOf
  let specs := proofOf.toList.map (·.1) |>.toArray.qsort (·.toString < ·.toString)
  let mut lines := #[]
  for s in specs do
    let deps := usedSpecs env specOf s proofOf[s]! |>.qsort (·.toString < ·.toString)
    let quoted := deps.toList.map fun d => s!"\"{d}\""
    lines := lines.push s!"  \"{s}\": [{", ".intercalate quoted}]"
  IO.println ("{\n" ++ ",\n".intercalate lines.toList ++ "\n}")
