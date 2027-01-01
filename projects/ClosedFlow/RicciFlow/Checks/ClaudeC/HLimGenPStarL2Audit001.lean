import RicciFlow.Bamler.Structure.HLimGenChartImageL2

/-! Audit (Lane C): hLim general-`n` port, row 8 — the chart-window `P*` statements, the pole
coordinate bound and the chart-image `L²` bound (`HLimGenChartWindowPStar.lean`,
`HLimGenChartImageL2.lean`). Axioms and banned-fragment closure scan. -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.centredChartWindowPStarGen
#print axioms RicciFlow.Bamler.Structure.centredChartWindowPStarLinearGen
#print axioms RicciFlow.Bamler.Structure.centredPolePStarCoordBoundGen
#print axioms RicciFlow.Bamler.Structure.eventually_volume_chartImage_leGen
#print axioms RicciFlow.Bamler.Structure.centredChartImageL2BoundGen
#print axioms RicciFlow.Bamler.Structure.centredChartWindowPStar_of_gen_four
#print axioms RicciFlow.Bamler.Structure.centredChartWindowPStarLinear_of_gen_four
#print axioms RicciFlow.Bamler.Structure.centredPolePStarCoordBound_of_gen_four
#print axioms RicciFlow.Bamler.Structure.centredChartImageL2Bound_of_gen_four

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

#banned_scan RicciFlow.Bamler.Structure.centredChartWindowPStarGen
#banned_scan RicciFlow.Bamler.Structure.centredChartWindowPStarLinearGen
#banned_scan RicciFlow.Bamler.Structure.centredPolePStarCoordBoundGen
#banned_scan RicciFlow.Bamler.Structure.eventually_volume_chartImage_leGen
#banned_scan RicciFlow.Bamler.Structure.centredChartImageL2BoundGen
#banned_scan RicciFlow.Bamler.Structure.centredChartWindowPStar_of_gen_four
#banned_scan RicciFlow.Bamler.Structure.centredChartWindowPStarLinear_of_gen_four
#banned_scan RicciFlow.Bamler.Structure.centredPolePStarCoordBound_of_gen_four
#banned_scan RicciFlow.Bamler.Structure.centredChartImageL2Bound_of_gen_four
