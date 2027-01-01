/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceChartCoreCoversProof

/-! # Axiom check: the covering child and the presentation over their leaves -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.rowSliceChartCovers_of_leaves
#print axioms RicciFlow.Bamler.Structure.rowSliceDiagonalCharts_of_leaves
#print axioms RicciFlow.Bamler.Structure.rowSlicePresentation_of_leaves
#print axioms RicciFlow.Bamler.Structure.rowSliceChartCovers_two_two
#print axioms RicciFlow.Bamler.Structure.rowSliceChartCovers_one_three
#print axioms RicciFlow.Bamler.Structure.rowSlicePresentation_two_two
#print axioms RicciFlow.Bamler.Structure.rowSlicePresentation_one_three

/-! Binder-cycle audit: the constant closure of each leaf statement and of each proof avoids
the forbidden nodes (level-three charts, Prop 17.x, Cor 17.2, the staged and uniform frontiers,
the Nash transfer, and every `NoncollapsedRFLimit*` result). -/

open Lean Elab Command

namespace ClaudeAChartCore001

/-- Names whose definitions are expanded in the closure. -/
def expandable (n : Name) : Bool :=
  match n.getRoot with
  | `RicciFlow => true
  | `DifferentialGeometry => true
  | `Bamler => true
  | `_private => true
  | _ => false

/-- The constant closure of `root`, through types, values and constructors. -/
def closure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := NameSet.empty.insert root
  let mut stack : Array Name := #[root]
  let mut fuel : Nat := 400000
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

/-- Forbidden name fragments. -/
def forbidden : List String :=
  ["TwoSplitConeLinkCharts", "Prop173", "Prop17", "Cor172", "LimitRowWindowNashTransfer",
   "ConeChartsProduction", "Staged", "staged", "prop161_frontier", "cor162_canonical_frontier",
   "CoverUnif", "UnifRStar", "Thm1528", "Thm1550", "Thm1560", "Thm1569",
   "NoncollapsedRFLimit", "hOther", "ConeChartsOfWorkingAssumption"]

/-- Project closure members (roots `RicciFlow`, `Bamler`) containing a fragment. -/
def hits (s : NameSet) (p : String) : List Name :=
  s.toList.filter fun n =>
    (n.getRoot == `RicciFlow || n.getRoot == `Bamler) && (n.toString.splitOn p).length > 1

#eval show CommandElabM Unit from do
  let env ← getEnv
  for root in [``RicciFlow.Bamler.Structure.RowSliceChartCoreStatement,
      ``RicciFlow.Bamler.Structure.RowSliceChartCoversStatement,
      ``RicciFlow.Bamler.Structure.RowSlicePointKernelLimitStatement,
      ``RicciFlow.Bamler.Structure.RowSliceCoreLocalChartsStatement,
      ``RicciFlow.Bamler.Structure.RowSlicePresentationStatement,
      ``RicciFlow.Bamler.Structure.rowSliceChartCovers_of_leaves,
      ``RicciFlow.Bamler.Structure.rowSlicePresentation_of_leaves] do
    let s := closure env root
    let bad := forbidden.flatMap (hits s)
    logInfo m!"{root}: closure size {s.size}; forbidden hits {bad}"
    unless bad.isEmpty do throwError "forbidden name in closure of {root}: {bad}"

end ClaudeAChartCore001
