/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171OtherDimensionsStagedThree

/-! # Check: the staged `hOther` at `Δ = 3` over its open children

Statements and `#print axioms` for the declarations of `Prop171OtherDimensionsStagedThree`,
then a constant-closure scan (types and values, theorems included) of the headline and of
each hypothesis statement for the forbidden nodes: `hOther`, Cor 17.2, `Unif`, the cone-chart
bootstrap and `hCharts`, Nash-transfer consumers, `prop161_frontier`,
`cor162_canonical_frontier`, `NoncollapsedRFLimit*`, `Box210NullEvery`, and the
four-dimensional `Prop173Statement`.
-/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#check @unitSplitStaticRadiusBound_of_selfsimilarGen
#check @workingAssumptionThree_of_allScalesGen
#check @canonicalSplittingRegularity_of_workingAssumption
#check @Prop171StaticConeStepThreeStatement
#check @prop171OtherDimensionsStaged''_three_of_children

#print axioms unitSplitStaticRadiusBound_of_selfsimilarGen
#print axioms workingAssumptionThree_of_allScalesGen
#print axioms canonicalSplittingRegularity_of_workingAssumption
#print axioms prop171OtherDimensionsStaged''_three_of_children

open Lean Elab Command

namespace ClaudeAHOtherStagedThree001

/-- Names whose definitions and proofs are expanded in the closure. -/
def expandable (n : Name) : Bool :=
  match n.getRoot with
  | `RicciFlow => true
  | `DifferentialGeometry => true
  | `Bamler => true
  | `_private => true
  | _ => false

/-- The constant closure of `root`, through types, values, proofs and constructors; the
constants in `stop` are recorded but not expanded. -/
def closure (env : Environment) (root : Name) (stop : List Name := []) : NameSet := Id.run do
  let mut seen : NameSet := NameSet.empty.insert root
  let mut stack : Array Name := #[root]
  let mut fuel : Nat := 2000000
  while stack.size > 0 && fuel > 0 do
    fuel := fuel - 1
    let n := stack.back!
    stack := stack.pop
    if !expandable n || stop.contains n then continue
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
  ["Prop171OtherDimensionsStatement", "Cor172", "cor172", "Unif", "ConeChartsOfWorkingAssumption",
   "TwoSplitConeLinkChartsStatement", "NashTransfer", "prop161_frontier",
   "cor162_canonical_frontier", "NoncollapsedRFLimit", "Box210NullEvery",
   "UnitStaticSplitOtherDimensions", "prop171OtherDimensions_frontier"]

/-- Forbidden exact names. -/
def forbiddenExact : List Name :=
  [``RicciFlow.Bamler.Structure.Prop173Statement]

/-- Project closure members (roots `RicciFlow`, `Bamler`) containing a fragment (the
fragment `Unif` is not matched inside `Uniform`/`uniform`). -/
def hits (s : NameSet) (p : String) : List Name :=
  s.toList.filter fun n =>
    let t := (n.toString.replace "Uniform" "").replace "uniform" ""
    (n.getRoot == `RicciFlow || n.getRoot == `Bamler) && (t.splitOn p).length > 1

/-- The proved `ℛ ⊆ ℛ*` (`limitRowRegularStar`), the permitted route. Its own proof contains
proved per-sequence Nash-transfer steps (`LimitRowRegularStarGoodPiece`), not `hnash` binders. -/
def regularStar : Name := ``RicciFlow.Bamler.Structure.limitRowRegularStar

/-- Fragments allowed only inside the closure of `limitRowRegularStar`. -/
def nashFragments : List String := ["NashTransfer"]

#eval show CommandElabM Unit from do
  let env ← getEnv
  for root in [``RicciFlow.Bamler.Structure.prop171OtherDimensionsStaged''_three_of_children,
      ``RicciFlow.Bamler.Structure.Prop171StaticConeStepThreeStatement,
      ``RicciFlow.Bamler.Structure.CodimTwoConeSliceLimitStatementGen,
      ``RicciFlow.Bamler.Structure.CentredSplitStaticEntropyLimitStatementGen,
      ``RicciFlow.Bamler.Structure.NSplitConeLinkChartsStagedStatementGen'] do
    let full := closure env root
    let s := closure env root [regularStar]
    let bad := forbidden.flatMap (hits s) ++ forbiddenExact.filter s.contains
    let viaStar := (forbidden.flatMap (hits full)).filter
      fun n => !nashFragments.any fun p => (n.toString.splitOn p).length > 1
    logInfo m!"{root}: full closure {full.size}, uses limitRowRegularStar \
      {full.contains regularStar}, Nash-transfer names only via it \
      {(nashFragments.flatMap (hits full)).length}; closure without expanding it {s.size}; \
      forbidden hits {bad}; non-Nash forbidden hits in the full closure {viaStar}"
    unless bad.isEmpty && viaStar.isEmpty do
      throwError "forbidden name in closure of {root}: {bad} {viaStar}"

end ClaudeAHOtherStagedThree001
