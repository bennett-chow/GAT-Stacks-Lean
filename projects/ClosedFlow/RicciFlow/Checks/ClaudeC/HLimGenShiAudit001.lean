import RicciFlow.Bamler.Structure.HLimGenShiAssembly

/-! Audit (Lane C): hLim general-`n` port, row 22 — the `CentredForwardInteriorShi` producer in
dimension `n` (`HLimGenShiStatements.lean`, `HLimGenShiPastBall.lean`, `HLimGenShiPastCurv.lean`,
`HLimGenShiTwoSided.lean`, `HLimGenShiAssembly.lean`). Axioms and banned-fragment closure scan,
plus the SameCharts fragments (AgeCompat, StaticChart, WorldlineBackward). -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.centredForwardInteriorShiGen
#print axioms RicciFlow.Bamler.Structure.centredForwardInteriorShiGen_of_jet_ball
#print axioms RicciFlow.Bamler.Structure.centredForwardInteriorShiGen_of_children
#print axioms RicciFlow.Bamler.Structure.centredForwardShiInputGen_of_children
#print axioms RicciFlow.Bamler.Structure.centredForwardCoordinateShiGen_of_children
#print axioms RicciFlow.Bamler.Structure.centredPastChartBallGen
#print axioms RicciFlow.Bamler.Structure.centredPastChartBallGen_of_capture'
#print axioms RicciFlow.Bamler.Structure.centredPastCurvDerivBoundGen_of_jet
#print axioms RicciFlow.Bamler.Structure.centredTwoSidedCoordinateShiGen
#print axioms RicciFlow.Bamler.Structure.centredForwardInteriorShiStatementGen_four
#print axioms RicciFlow.Bamler.Structure.centredPastChartBallStatementGen_four
#print axioms RicciFlow.Bamler.Structure.centredForwardInteriorShi_of_gen_four
#print axioms RicciFlow.Bamler.Structure.centredForwardShiInput_of_gen_four
#print axioms RicciFlow.Bamler.Structure.centredForwardCoordinateShi_of_gen_four
#print axioms RicciFlow.Bamler.Structure.centredPastChartBall_of_gen_four
#print axioms RicciFlow.Bamler.Structure.centredPastCurvDerivBound_of_gen_four
#print axioms RicciFlow.Bamler.Structure.centredTwoSidedCoordinateShi_of_gen_four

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

#banned_scan RicciFlow.Bamler.Structure.centredForwardInteriorShiGen
#banned_scan RicciFlow.Bamler.Structure.centredForwardInteriorShiGen_of_jet_ball
#banned_scan RicciFlow.Bamler.Structure.centredForwardInteriorShiGen_of_children
#banned_scan RicciFlow.Bamler.Structure.centredForwardShiInputGen_of_children
#banned_scan RicciFlow.Bamler.Structure.centredForwardCoordinateShiGen_of_children
#banned_scan RicciFlow.Bamler.Structure.centredPastChartBallGen
#banned_scan RicciFlow.Bamler.Structure.centredPastChartBallGen_of_capture'
#banned_scan RicciFlow.Bamler.Structure.centredPastCurvDerivBoundGen_of_jet
#banned_scan RicciFlow.Bamler.Structure.centredTwoSidedCoordinateShiGen
#banned_scan RicciFlow.Bamler.Structure.centredForwardInteriorShiStatementGen_four
#banned_scan RicciFlow.Bamler.Structure.centredPastChartBallStatementGen_four
#banned_scan RicciFlow.Bamler.Structure.centredForwardInteriorShi_of_gen_four
#banned_scan RicciFlow.Bamler.Structure.centredForwardShiInput_of_gen_four
#banned_scan RicciFlow.Bamler.Structure.centredForwardCoordinateShi_of_gen_four
#banned_scan RicciFlow.Bamler.Structure.centredPastChartBall_of_gen_four
#banned_scan RicciFlow.Bamler.Structure.centredPastCurvDerivBound_of_gen_four
#banned_scan RicciFlow.Bamler.Structure.centredTwoSidedCoordinateShi_of_gen_four
