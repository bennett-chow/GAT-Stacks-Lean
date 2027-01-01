/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatComponentChildren

/-! # Axiom audit and closure scan (Claude A): flat component and past Ricci flatness children

`CentredLimitFlatComponentChildren.lean`: the children of `CentredLimitFlatComponentStatement`
and `CentredLimitPastRicciFlatStatement`, and their assemblies. The scan walks the transitive
constant closure (types, values, proofs, constructors) of each root. It reports project
constants whose names contain a forbidden fragment: the lane's forbidden list and the regress
guard (`CentredPastRadiusFloor`, `CentredPastWindowCurvatureBound`, `CentredPastEnlarged`,
`CentredPastCurvatureDecay`). -/

set_option autoImplicit false

open Lean Elab Command

namespace ClaudeAFlatCompKids001

/-- Names whose declarations are expanded. -/
def expandable (n : Name) : Bool :=
  match n.getRoot with
  | `RicciFlow => true
  | `DifferentialGeometry => true
  | `Bamler => true
  | `BamStructBoxes => true
  | `_private => true
  | _ => false

/-- Constant closure through types, values, proofs and constructors. -/
def closure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := NameSet.empty.insert root
  let mut stack : Array Name := #[root]
  let mut fuel : Nat := 3000000
  while stack.size > 0 && fuel > 0 do
    fuel := fuel - 1
    let n := stack.back!
    stack := stack.pop
    if !expandable n then continue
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

/-- Project constants of `s` whose name contains `p` (and not `ex`). -/
def hits (s : NameSet) (p : String) (ex : List String := []) : List Name :=
  s.toList.filter fun n =>
    let t := n.toString
    n.getRoot != `Lean && n.getRoot != `Mathlib && (t.splitOn p).length > 1 &&
      ex.all fun e => (t.splitOn e).length ≤ 1

/-- Forbidden fragments, with the regress guard. -/
def forbidden : List (String × List String) :=
  [("CentredPastRadiusFloor", []), ("CentredPastWindowCurvatureBound", []),
   ("CentredPastEnlarged", []), ("CentredPastCurvatureDecay", []),
   ("Box210NullEvery", []), ("NashTransfer", []), ("Prop173", []), ("Cor172", []),
   ("Unif", ["Uniform", "uniform", "UnifLocDoubling"]), ("NullEvery", []), ("FixedTimeNull", []),
   ("SingularSliceNull", []), ("prop161_frontier", []), ("cor162_canonical_frontier", []),
   ("NoncollapsedRFLimit", []), ("hBoot", []), ("hCharts", []), ("hOther", [])]

def report (root : Name) : CommandElabM Unit := do
  let env ← getEnv
  let s := closure env root
  let bad := forbidden.flatMap fun (p, ex) => hits s p ex
  logInfo m!"{root}: closure size {s.size}; hits ({bad.length}) {bad}"

end ClaudeAFlatCompKids001

open RicciFlow.Bamler.Structure

#check @CentredPastRows.baseRow
#check @CentredBaseEntropyStatement
#check @CentredBaseRowStaticStatement
#check @CentredLimitBaseChangeRicciStatement
#check @CentredLimitFiberSurvivalStatement
#check @CentredLimitFlatProductComponentStatement
#check @centredLimitPastRicciFlat_of_children
#check @centredLimitPastRicciFlat_of_children_closed
#check @centredLimitFlatComponent_of_children

#print axioms centredLimitPastRicciFlat_of_children
#print axioms centredLimitPastRicciFlat_of_children_closed
#print axioms centredLimitFlatComponent_of_children

#eval ClaudeAFlatCompKids001.report
  ``RicciFlow.Bamler.Structure.centredLimitPastRicciFlat_of_children
#eval ClaudeAFlatCompKids001.report
  ``RicciFlow.Bamler.Structure.centredLimitFlatComponent_of_children
#eval ClaudeAFlatCompKids001.report
  ``RicciFlow.Bamler.Structure.centredLimitPastRicciFlat_of_children_closed
