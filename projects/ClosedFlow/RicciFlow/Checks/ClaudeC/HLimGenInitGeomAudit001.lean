import RicciFlow.Bamler.Structure.HLimGenChartsInitialGeometry

/-! Audit (Lane C): hLim general-`n` port, row 18 part — `ChartsInitialGeometryStatementGen E n`
closed for every `n` (`HLimGenControlledChart.lean`, `HLimGenChartsScalarVanish.lean`,
`HLimGenChartsInitialGeometry.lean`), with rows 3 and 5 binder-free. Axioms and banned-fragment
closure scan, plus the SameCharts fragments (AgeCompat, StaticChart, WorldlineBackward). -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.chartsInitialGeometryGen
#print axioms RicciFlow.Bamler.Structure.forwardWindowShiGen
#print axioms RicciFlow.Bamler.Structure.forwardFlatChartsGen
#print axioms RicciFlow.Bamler.Structure.chartsInitialGeometryGen_of_children'
#print axioms RicciFlow.Bamler.Structure.chartsControlledChartStatementGen'
#print axioms RicciFlow.Bamler.Structure.chartsScalarVanishGen
#print axioms RicciFlow.Bamler.Structure.exists_controlledChart_of_coeffGen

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
    "StaticChart", "WorldlineBackward", "worldlineComplete"]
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

#banned_scan RicciFlow.Bamler.Structure.chartsInitialGeometryGen
#banned_scan RicciFlow.Bamler.Structure.forwardWindowShiGen
#banned_scan RicciFlow.Bamler.Structure.forwardFlatChartsGen
#banned_scan RicciFlow.Bamler.Structure.chartsInitialGeometryGen_of_children'
#banned_scan RicciFlow.Bamler.Structure.chartsControlledChartStatementGen'
#banned_scan RicciFlow.Bamler.Structure.chartsScalarVanishGen
#banned_scan RicciFlow.Bamler.Structure.exists_controlledChart_of_coeffGen
