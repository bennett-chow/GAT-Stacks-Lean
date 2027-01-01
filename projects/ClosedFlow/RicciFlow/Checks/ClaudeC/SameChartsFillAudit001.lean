import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsFillAssembly

/-! Audit (Lane C): axioms, banned-fragment and worldline-fragment scans of the SameCharts fill
(capture over AgeCapture + StaticExtendUniform; metric transfer over the varying metric
transport; exhaustion over the three controls). -/

set_option linter.style.longLine false

open Lean Elab Command in
/-- List the project constants of the closure whose names contain a banned fragment. -/
elab "#banned_scan " id:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["Box210NullEvery", "thm_2_5", "RadiusTransfer", "NashTransfer",
    "RRstar", "StarCover", "SubseqSmoothSubset", "Thm214Nash", "thm214Nash", "NullEvery",
    "Unif", "LimitRegularFlatGen", "limitRegularFlatGen", "LimitFromStrongSplitting",
    "limitFromStrongSplitting", "Thm1550", "thm1550", "WorkingAssumption", "workingAssumption",
    "EpsRegCodimTwo", "epsRegCodimTwo", "Prop161", "prop161", "WindowNull"]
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

open Lean Elab Command in
/-- List the project constants of the closure whose names contain a worldline fragment. -/
elab "#worldline_scan " id:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["AgeCompat", "ageCompat", "StaticChart", "staticChart",
    "WorldlineBackward", "worldlineBackward", "WorldlineComplete", "worldlineComplete"]
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[id.getId]
  let mut hits : Array Name := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let s := n.toString
    if (has s "RicciFlow" || has s "Bamler") && frags.any (has s ·) then hits := hits.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  logInfo m!"{id.getId}: closure {seen.size}; worldline-fragment hits: {hits.toList}"

#print axioms RicciFlow.Bamler.Structure.mapCInfConvergenceOnCompacts_postcomp_fixed
#print axioms RicciFlow.Bamler.Structure.regularChart_mem_limitRowStar
#print axioms RicciFlow.Bamler.Structure.codimTwoConeSameChartsPatchCapture_of_children
#print axioms RicciFlow.Bamler.Structure.codimTwoConeSameChartsMetricTransfer_of_capture
#print axioms RicciFlow.Bamler.Structure.codimTwoConeSameChartsExhaustionTransfer_of_controls
#print axioms RicciFlow.Bamler.Structure.codimTwoConeSameChartsCoordTransfer_of_fill
#print axioms RicciFlow.Bamler.Structure.codimTwoConeSameChartsRadialTransfer_of_fill
#print axioms RicciFlow.Bamler.Structure.codimTwoConeSameChartsMetricTransfer_of_fill

#banned_scan RicciFlow.Bamler.Structure.codimTwoConeSameChartsPatchCapture_of_children
#banned_scan RicciFlow.Bamler.Structure.codimTwoConeSameChartsMetricTransfer_of_capture
#banned_scan RicciFlow.Bamler.Structure.codimTwoConeSameChartsExhaustionTransfer_of_controls
#banned_scan RicciFlow.Bamler.Structure.codimTwoConeSameChartsCoordTransfer_of_fill
#banned_scan RicciFlow.Bamler.Structure.codimTwoConeSameChartsRadialTransfer_of_fill
#banned_scan RicciFlow.Bamler.Structure.codimTwoConeSameChartsMetricTransfer_of_fill
#banned_scan RicciFlow.Bamler.Structure.CodimTwoConeSameChartsAgeCaptureStatementGen
#banned_scan RicciFlow.Bamler.Structure.CodimTwoRegularChartStaticExtendUniformStatementGen
#banned_scan RicciFlow.Bamler.Structure.LimitRowSpacetimeSliceMetricTransportStatement'

#worldline_scan RicciFlow.Bamler.Structure.codimTwoConeSameChartsPatchCapture_of_children
#worldline_scan RicciFlow.Bamler.Structure.codimTwoConeSameChartsMetricTransfer_of_capture
#worldline_scan RicciFlow.Bamler.Structure.codimTwoConeSameChartsExhaustionTransfer_of_controls
#worldline_scan RicciFlow.Bamler.Structure.codimTwoConeSameChartsCoordTransfer_of_fill
#worldline_scan RicciFlow.Bamler.Structure.codimTwoConeSameChartsRadialTransfer_of_fill
#worldline_scan RicciFlow.Bamler.Structure.codimTwoConeSameChartsMetricTransfer_of_fill
#worldline_scan RicciFlow.Bamler.Structure.CodimTwoConeSameChartsAgeCaptureStatementGen
#worldline_scan RicciFlow.Bamler.Structure.CodimTwoRegularChartStaticExtendUniformStatementGen
#worldline_scan RicciFlow.Bamler.Structure.LimitRowSpacetimeSliceMetricTransportStatement'

#banned_scan RicciFlow.Bamler.Structure.limitRowRegularStar
