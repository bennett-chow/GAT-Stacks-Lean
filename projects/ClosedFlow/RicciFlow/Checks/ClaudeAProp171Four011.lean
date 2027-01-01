/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171FourFrontierV13

/-! # Check: V13 headline at HEAD, axioms, and a banned-name scan over the proof-term closure

Rebuilds `prop171Gen_four_of_twoLeaves`, prints its type and axioms, and walks its constant
closure through types and values, theorem proofs included. Every project constant (roots
`RicciFlow`, `Bamler`, `BamStructBoxes`) whose name contains a banned fragment is listed with its
kind. Allowed: kernel-proved, hypothesis-free dischargers (theorems) and the `def`s of statements
they prove. Fails on any banned `axiom`/`opaque`/other constant. -/

set_option autoImplicit false

#check @RicciFlow.Bamler.Structure.prop171Gen_four_of_twoLeaves
#print axioms RicciFlow.Bamler.Structure.prop171Gen_four_of_twoLeaves

open Lean Elab Command

namespace ClaudeAProp171Four011

/-- Project roots. -/
def isProject (n : Name) : Bool :=
  match n.getRoot with
  | `RicciFlow => true
  | `Bamler => true
  | `BamStructBoxes => true
  | `_private => true
  | _ => false

/-- The constant closure of `root` through types, all values (theorems included) and
constructors; non-project constants are recorded but not expanded. -/
def closure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := NameSet.empty.insert root
  let mut stack : Array Name := #[root]
  let mut fuel : Nat := 2000000
  while stack.size > 0 && fuel > 0 do
    fuel := fuel - 1
    let n := stack.back!
    stack := stack.pop
    if !(isProject n || n == root) then continue
    let some ci := env.find? n | continue
    let mut deps := ci.type.getUsedConstants
    match ci with
    | .defnInfo d => deps := deps ++ d.value.getUsedConstants
    | .thmInfo t => deps := deps ++ t.value.getUsedConstants
    | .opaqueInfo o => deps := deps ++ o.value.getUsedConstants
    | .inductInfo i => deps := deps ++ i.ctors.toArray
    | _ => pure ()
    for d in deps do
      if !seen.contains d then
        seen := seen.insert d
        stack := stack.push d
  return seen

/-- Banned fragments (binders, frontier premises and unproved statements). -/
def banned : List String :=
  ["hCharts", "Prop173", "prop173", "Cor172", "cor172", "Unif", "hOther",
   "NashTransfer", "prop161_frontier", "cor162_canonical_frontier", "NoncollapsedRFLimit",
   "noncollapsedRFLimit", "Box210NullEvery", "hBoot", "CentredPastRadiusFloor",
   "WindowCurvatureBound", "Enlarged", "enlarged", "CurvatureDecay"]

/-- Kind of a constant. -/
def kind (env : Environment) (n : Name) : String :=
  match env.find? n with
  | some (.thmInfo _) => "thm"
  | some (.defnInfo _) => "def"
  | some (.axiomInfo _) => "AXIOM"
  | some (.opaqueInfo _) => "OPAQUE"
  | some (.inductInfo _) => "ind"
  | some (.ctorInfo _) => "ctor"
  | some (.recInfo _) => "rec"
  | some (.quotInfo _) => "quot"
  | none => "MISSING"

#eval show CommandElabM Unit from do
  let env ← getEnv
  let root := ``RicciFlow.Bamler.Structure.prop171Gen_four_of_twoLeaves
  let s := closure env root
  let hits := s.toList.filter fun n =>
    isProject n && banned.any fun p => (n.toString.splitOn p).length > 1
  let bad := hits.filter fun n => !(["thm", "def", "ind", "ctor", "rec"].contains (kind env n))
  let lines := hits.map fun n => s!"{kind env n} {n}"
  logInfo m!"closure size {s.size}; banned-fragment project constants {hits.length}; \
    non-proof kinds {bad.length}\n{String.intercalate "\n" lines}"
  unless bad.isEmpty do throwError "banned non-proof constant in closure: {bad}"

end ClaudeAProp171Four011
