import RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingChildren
import RicciFlow.Checks.ClaudeC.SpacetimeSplittingToyRefute001

/-! Audit (Lane C): the frozen `CentredLimitSpacetimeSplittingStatement` (Bamler III l.7131) and
its toy refutation checks. Axioms and banned-fragment closure scan, with the gap fragments
`SurvivalFloorExit` and `CodimTwoWorldlineEndpointRadiusFloor`. -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingStatement
#print axioms RicciFlow.Bamler.Structure.IsPastSpacetimeSplitting
#print axioms RicciFlowToy.SpacetimeSplittingCheck.toySplit_flat
#print axioms RicciFlowToy.SpacetimeSplittingCheck.not_invariant_pointSingular
#print axioms RicciFlowToy.SpacetimeSplittingCheck.phiBad_not_isometry
#print axioms RicciFlowToy.SpacetimeSplittingCheck.drift_not_toySplit
#print axioms RicciFlowToy.SpacetimeSplittingCheck.toySplit_exitR
#print axioms RicciFlowToy.SpacetimeSplittingCheck.exitR_firstExit

open Lean Elab Command in
/-- List the project constants of the closure whose names contain a banned fragment. -/
elab "#banned_scan " id:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["Box210NullEvery", "thm_2_5", "RadiusTransfer", "NashTransfer",
    "RRstar", "StarCover", "SubseqSmoothSubset", "Thm214Nash", "thm214Nash", "NullEvery",
    "Unif", "LimitRegularFlatGen", "limitRegularFlatGen", "LimitFromStrongSplitting",
    "limitFromStrongSplitting", "Thm1550", "thm1550", "WorkingAssumption", "workingAssumption",
    "EpsRegCodimTwo", "epsRegCodimTwo", "Prop161", "prop161", "WindowNull", "AgeCompat",
    "StaticChart", "WorldlineBackward", "worldlineComplete",
    "Enlarged", "RadiusFloor", "WindowCurvatureBound", "CurvatureDecay",
    "SurvivalFloorExit", "CodimTwoWorldlineEndpointRadiusFloor"]
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[id.getId]
  let mut hits : Array Name := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let s := n.toString
    if (has s "RicciFlow" || has s "Bamler") && frags.any (has s ·) &&
        !(has s "Uniform") then hits := hits.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  logInfo m!"{id.getId}: closure {seen.size}; banned-fragment hits: {hits.toList}"

#banned_scan RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingStatement
#banned_scan RicciFlow.Bamler.Structure.IsPastSpacetimeSplitting
