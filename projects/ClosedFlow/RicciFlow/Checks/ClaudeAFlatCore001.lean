/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreProof

/-! # Axiom check: the past fiber limit and the blow-down charts over the flat core

`centredSplitStaticPastFiberLimit''_of_core`, `centredSplitStaticPastFiberLimit_of_core` and
`centredBlowDownCharts_of_core` close the frozen statements over the three children
`CentredFlatCoreStatement`, `FlatFourModelStatement` and `ChartsInitialGeometryStatement`.

Binder-cycle audit. The constant closures of the three children avoid the forbidden nodes
(Prop 17.x, Cor 17.2, staged/uniform frontiers, the window Nash transfer, the Prop 16.1 /
Cor 16.2 frontiers, Thm 15.xx statements), the three targets and their consumers. The proof
closures of the assembly theorems avoid the consumers.
-/

set_option autoImplicit false
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open RicciFlow.Geometry.ModelChange
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
end RicciFlow.Bamler.Structure

#print axioms RicciFlow.Bamler.Structure.norm_iteratedFDeriv_comp_smul_le
#print axioms RicciFlow.Bamler.Structure.norm_iteratedFDeriv_const_mul_le
#print axioms RicciFlow.Bamler.Structure.centredBlowDownRow_chart_coeff
#print axioms RicciFlow.Bamler.Structure.centredBlowDownCoordinates_chart_bound
#print axioms RicciFlow.Bamler.Structure.centredBlowDownCharts_of_core
#print axioms RicciFlow.Bamler.Structure.centredSplitStaticPastFiberLimit''_of_core
#print axioms RicciFlow.Bamler.Structure.centredSplitStaticPastFiberLimit_of_core

open Lean Elab Command

namespace ClaudeAFlatCore001

/-- Names whose definitions are expanded in the closure. -/
def expandable (n : Name) : Bool :=
  match n.getRoot with
  | `RicciFlow => true
  | `DifferentialGeometry => true
  | `Bamler => true
  | `_private => true
  | _ => false

/-- The constant closure of `root`, through types, values and constructors; theorem proofs
are expanded only when `proofs` is set. -/
def closure (env : Environment) (root : Name) (proofs : Bool := false) : NameSet := Id.run do
  let mut seen : NameSet := NameSet.empty.insert root
  let mut stack : Array Name := #[root]
  let mut fuel : Nat := 2000000
  while stack.size > 0 && fuel > 0 do
    fuel := fuel - 1
    let n := stack.back!
    stack := stack.pop
    if !expandable n then continue
    let some ci := env.find? n | continue
    let mut deps := ci.type.getUsedConstants
    match ci with
    | .defnInfo d => deps := deps ++ d.value.getUsedConstants
    | .opaqueInfo o => deps := deps ++ o.value.getUsedConstants
    | .inductInfo i => deps := deps ++ i.ctors.toArray
    | .thmInfo t => if proofs then deps := deps ++ t.value.getUsedConstants
    | _ => pure ()
    for d in deps do
      if !seen.contains d then
        seen := seen.insert d
        stack := stack.push d
  return seen

/-- Forbidden name fragments for the child statements. -/
def forbidden : List String :=
  ["TwoSplitConeLinkCharts", "Prop173", "Prop17", "Cor172", "LimitRowWindowNashTransfer",
   "ConeChartsProduction", "Staged", "prop161_frontier", "cor162_canonical_frontier",
   "Unif", "Thm1528", "Thm1550", "Thm1560", "Thm1569"]

/-- The targets and their consumers. -/
def targetsAndConsumers : List String :=
  ["CentredSplitStaticPastFiberLimitStatement", "CentredBlowDownChartsStatement",
   "CentredSplitStaticFiberLimitStatement", "CentredSplitStaticLimitStatement",
   "CentredBlowDownSubseqEntropyStatement", "CentredBlowDownEntropy",
   "centredEntropy_fixedScale_tendsto_zero", "CentredSplitStaticEntropyLimit",
   "centredBlowDownEntropy_of_subseq"]

/-- Consumers only. -/
def consumers : List String :=
  ["CentredSplitStaticFiberLimitStatement", "CentredSplitStaticLimitStatement",
   "CentredBlowDownSubseqEntropyStatement", "CentredBlowDownEntropy",
   "centredEntropy_fixedScale_tendsto_zero", "CentredSplitStaticEntropyLimit",
   "centredBlowDownEntropy_of_subseq", "centredSplitStaticFiberLimit_of",
   "centredBlowDownSubseqEntropy_of_children"]

/-- Project closure members (roots `RicciFlow`, `Bamler`) containing a fragment. -/
def hits (s : NameSet) (p : String) : List Name :=
  s.toList.filter fun n =>
    (n.getRoot == `RicciFlow || n.getRoot == `Bamler) && (n.toString.splitOn p).length > 1

#eval show CommandElabM Unit from do
  let env ← getEnv
  for root in [``RicciFlow.Bamler.Structure.CentredFlatCoreStatement,
      ``RicciFlow.Bamler.Structure.FlatFourModelStatement,
      ``RicciFlow.Bamler.Structure.ChartsInitialGeometryStatement] do
    let s := closure env root
    let bad := (forbidden ++ targetsAndConsumers).flatMap (hits s)
    logInfo m!"{root}: closure size {s.size}; forbidden/target hits {bad}"
    unless bad.isEmpty do throwError "forbidden name in closure of child {root}: {bad}"
  for root in [``RicciFlow.Bamler.Structure.centredBlowDownCharts_of_core,
      ``RicciFlow.Bamler.Structure.centredSplitStaticPastFiberLimit''_of_core,
      ``RicciFlow.Bamler.Structure.centredSplitStaticPastFiberLimit_of_core] do
    let s := closure env root (proofs := true)
    let bad := consumers.flatMap (hits s)
    logInfo m!"{root}: proof closure size {s.size}; consumer hits {bad}"
    unless bad.isEmpty do throwError "consumer in proof closure of {root}: {bad}"

end ClaudeAFlatCore001
