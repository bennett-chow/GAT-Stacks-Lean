/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FrontierGen

/-! # Axiom check: the first layer of Proposition 17.3 in dimension `n`

`#print axioms` for every declaration proved in `Prop173FrontierGen.lean`, then a binder
closure scan: the constant closure of each child statement and each frontier binder avoids
the target (`Prop173Statement*`, the radius bounds), its consumers (Prop 17.1, Cor 17.2, the
`hOther` family) and the other forbidden nodes.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.exists_splitStaticSelfsimilar_counterexample_sequenceGen
#print axioms RicciFlow.Bamler.Structure.normalizedSplitRowsGen_two_iff
#print axioms RicciFlow.Bamler.Structure.lintegral_exp_neg_div_sq_norm_euclidean
#print axioms RicciFlow.Bamler.Structure.nSplitConeMeasure_univ
#print axioms RicciFlow.Bamler.Structure.NormalizedSplitRowsGen.exists_entropy_gap
#print axioms RicciFlow.Bamler.Structure.NSplitConeLinkCharts.length_le
#print axioms RicciFlow.Bamler.Structure.selectedFiberConeLinkGen_of_children
#print axioms RicciFlow.Bamler.Structure.prop173StatementGen_of_children
#print axioms RicciFlow.Bamler.Structure.prop173StatementGen_of_coneChildren
#print axioms RicciFlow.Bamler.Structure.splitInteriorPoleNormalizationGen_four
#print axioms RicciFlow.Bamler.Structure.negativeEntropyGapGen_four
#print axioms RicciFlow.Bamler.Structure.epsRegCodimTwoDomain_frontierGenN
#print axioms RicciFlow.Bamler.Structure.nSplitConeLinkCharts_of_staged
#print axioms RicciFlow.Bamler.Structure.prop173StatementGen_frontier

open Lean Elab Command

namespace ClaudeAProp173Gen001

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
  ["Prop173Statement", "RadiusBoundGen", "UnitTwoSplitStaticSelfsimilarRadiusBound",
   "SelectedFiberConeLinkStatement", "Prop171", "Cor172", "OtherDimensions",
   "LimitRowWindowNashTransfer", "prop161_frontier", "cor162_canonical_frontier", "Unif"]

/-- Project closure members (roots `RicciFlow`, `Bamler`) containing a fragment. -/
def hits (s : NameSet) (p : String) : List Name :=
  s.toList.filter fun n =>
    (n.getRoot == `RicciFlow || n.getRoot == `Bamler) && (n.toString.splitOn p).length > 1

#eval show CommandElabM Unit from do
  let env ← getEnv
  for root in [``RicciFlow.Bamler.Structure.SplitInteriorPoleNormalizationStatementGen,
      ``RicciFlow.Bamler.Structure.SelectedFiberFloorStatementGen,
      ``RicciFlow.Bamler.Structure.LowDimensionRadiusTopStatement,
      ``RicciFlow.Bamler.Structure.NSplitConeLinkChartsStatementGen,
      ``RicciFlow.Bamler.Structure.NSplitConeLinkChartsStagedStatementGen',
      ``RicciFlow.Bamler.Structure.NSplitConeLinkCompletenessStatementGen,
      ``RicciFlow.Bamler.Structure.NegativeEntropyGapStatementGen,
      ``RicciFlow.Bamler.Structure.CentredSplitStaticEntropyLimitStatementGen,
      ``RicciFlow.Bamler.Structure.SelectedFiberFloorReductionStatementGen,
      ``RicciFlow.Bamler.Structure.CodimTwoFlatLimitScalarStatementGen,
      ``RicciFlow.Bamler.Structure.CodimTwoConeSliceLimitStatementGen,
      ``RicciFlow.Bamler.Structure.CodimTwoHalfSpaceDegreeStatementGen,
      ``RicciFlow.Bamler.Structure.CanonicalSplittingRegularity,
      ``RicciFlow.Bamler.Structure.Thm1528NullSliceAEStatement,
      ``RicciFlow.Bamler.Structure.Thm1550Statement,
      ``RicciFlow.Bamler.Structure.Thm1560StaticStatement,
      ``RicciFlow.Bamler.Structure.Thm1569Statement,
      ``RicciFlow.Bamler.Structure.SplitConeLimitStatementGen'] do
    let s := closure env root
    let bad := forbidden.flatMap (hits s)
    logInfo m!"{root}: closure size {s.size}; forbidden hits {bad}"
    unless bad.isEmpty do throwError "forbidden name in closure of {root}: {bad}"

end ClaudeAProp173Gen001
