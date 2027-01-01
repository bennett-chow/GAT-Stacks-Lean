/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.TwoSplitConeLinkChartsClosed

/-! # Check: `hCharts` closed over the dimension-`n` route

Statements and `#print axioms` for the declarations of `TwoSplitConeLinkChartsClosed`, then a
constant-closure scan (types and values, theorems included) of the headline and of each
open-leaf statement for the forbidden nodes: `hCharts` itself (in the leaves), Prop 17.3,
`hOther`, Cor 17.2, `Unif`, the cone-chart bootstrap `hBoot`, Nash-transfer consumers,
`prop161_frontier`, `cor162_canonical_frontier`, `NoncollapsedRFLimit*`, `Box210NullEvery`.
The headline's own conclusion is `TwoSplitConeLinkChartsStatement`, so that fragment is
checked only on the leaves and on the bridge's hypothesis. `ℛ ⊆ ℛ*` is admitted only through
the proved `limitRowRegularStar` (inside the proofs of `splitConeLimitStatementGen'_two_proved`
and `codimTwoFlatLimitScalarGen_along`): proof-closure hits inside its closure (its internal,
proved Nash-transfer steps) are reported per discharger; any other hit fails the check.
-/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#check @twoSplitConeLinkCharts_closed
#check @twoSplitConeLinkCharts_closed_euclidean
#check @twoSplitConeLinkCharts_of_nSplitGen

#print axioms splitPairCLE_apply
#print axioms twoSplitPolarCLE_apply
#print axioms nSplitConeQuadratic_twoSplitPolar
#print axioms nSplitConePotential_twoSplitPolar
#print axioms nSplitConeDensity_twoSplitPolar
#print axioms twoSplitPolar_measurePreserving
#print axioms twoSplitConeMeasure_map
#print axioms comap_comp_measurableEquiv
#print axioms integral_map_val_comap_preimage
#print axioms nonempty_twoSplitConeLinkCharts_of_nSplit
#print axioms twoSplitConeLinkCharts_of_nSplitGen
#print axioms twoSplitConeLinkCharts_closed
#print axioms twoSplitConeLinkCharts_closed_euclidean

open Lean Elab Command

namespace ClaudeAHChartsClosed001

/-- Names whose definitions and proofs are expanded in the closure. -/
def expandable (n : Name) : Bool :=
  match n.getRoot with
  | `RicciFlow => true
  | `DifferentialGeometry => true
  | `Bamler => true
  | `_private => true
  | _ => false

/-- The constant closure of `root`, through types, values, proofs and constructors. -/
def closure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := NameSet.empty.insert root
  let mut stack : Array Name := #[root]
  let mut fuel : Nat := 4000000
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

/-- Forbidden name fragments, everywhere. -/
def forbidden : List String :=
  ["Prop171OtherDimensionsStatement", "Cor172", "cor172", "Unif", "ConeChartsOfWorkingAssumption",
   "NashTransfer", "prop161_frontier", "cor162_canonical_frontier", "NoncollapsedRFLimit",
   "Box210NullEvery", "prop173_frontier", "Prop173Statement"]

/-- Forbidden in the leaves and in the bridge hypothesis (the headline concludes it). -/
def forbiddenLeaf : List String :=
  ["TwoSplitConeLinkChartsStatement", "twoSplitConeLinkCharts_of"]

/-- Project closure members (roots `RicciFlow`, `Bamler`) containing a fragment. The word
`Uniform` (as in `EventuallyUniformlySmoothOn`) is erased first, so that the fragment `Unif`
matches only the `Unif` nodes (`…StarCoverUnif…`). -/
def hits (s : NameSet) (p : String) : List Name :=
  s.toList.filter fun n =>
    (n.getRoot == `RicciFlow || n.getRoot == `Bamler) &&
      ((n.toString.replace "Uniform" "").splitOn p).length > 1

#eval show CommandElabM Unit from do
  let env ← getEnv
  -- `ℛ ⊆ ℛ*` is admitted only through the proved `limitRowRegularStar`; hits inside its
  -- closure are reported, every other hit fails the check.
  let star := closure env ``RicciFlow.Bamler.Structure.limitRowRegularStar
  logInfo m!"limitRowRegularStar: forbidden hits inside its closure \
    {forbidden.flatMap (hits star)}"
  for root in [``RicciFlow.Bamler.Structure.splitConeLimitStatementGen'_two_proved,
      ``RicciFlow.Bamler.Structure.codimTwoFlatLimitScalarGen_along,
      ``RicciFlow.Bamler.Structure.codimTwoHalfSpaceDegreeGen,
      ``RicciFlow.Bamler.Structure.workingAssumptionTwo_frontierGen,
      ``RicciFlow.Analysis.Manifold.arcLengthCircleStatement,
      ``RicciFlow.Bamler.Structure.nConeSectorGeometryGen_sector,
      ``RicciFlow.Bamler.Structure.nConeSectorTestsGen_of_truncation_children,
      ``RicciFlow.Bamler.Structure.nSplitConeLinkCharts_of_coneLimitGen',
      ``RicciFlow.Bamler.Structure.twoSplitConeLinkCharts_of_nSplitGen,
      ``RicciFlow.Bamler.Structure.twoSplitConeLinkCharts_closed_euclidean,
      ``RicciFlow.Bamler.Structure.twoSplitConeLinkCharts_closed] do
    let s := closure env root
    let bad := forbidden.flatMap (hits s)
    let outside := bad.filter fun n => !star.contains n
    logInfo m!"{root}: closure size {s.size}; contains limitRowRegularStar \
      {s.contains ``RicciFlow.Bamler.Structure.limitRowRegularStar}; forbidden hits {bad}; \
      outside limitRowRegularStar {outside}"
    unless outside.isEmpty do throwError "forbidden name in closure of {root}: {outside}"
  for root in [``RicciFlow.Bamler.Structure.CodimTwoConeSliceLimitStatementGen,
      ``RicciFlow.Analysis.Manifold.PullbackMetricTransferStatement,
      ``RicciFlow.Bamler.Structure.NConeSectorMeasureStatementGen,
      ``RicciFlow.Bamler.Structure.NConeSectorFixedTruncationStatementGen,
      ``RicciFlow.Bamler.Structure.NConeSectorRowVertexStatementGen,
      ``RicciFlow.Bamler.Structure.NSplitConeLinkChartsStatementGen] do
    let s := closure env root
    let bad := (forbidden ++ forbiddenLeaf).flatMap (hits s)
    logInfo m!"{root}: closure size {s.size}; forbidden hits {bad}"
    unless bad.isEmpty do throwError "forbidden name in closure of {root}: {bad}"

end ClaudeAHChartsClosed001
