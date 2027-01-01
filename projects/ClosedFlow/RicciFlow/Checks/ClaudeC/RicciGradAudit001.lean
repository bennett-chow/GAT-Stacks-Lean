import RicciFlow.Bamler.Structure.RicciFlowParallelGradientConstProof

/-! Audit (Lane C): `ricciFlowParallelGradientConst` proves the generic child
`RicciFlowParallelGradientConstStatement`, and with it
`pastChartGradientTimeIndependent'_of_child` closes `PastChartGradientTimeIndependentStatement'`.
Axioms and banned-fragment closure scan. -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.leviCivita_gradFun_eq_zero_of_hess
#print axioms RicciFlow.Bamler.Structure.ricciTensor_gradFun_eq_zero_of_hess
#print axioms RicciFlow.Bamler.Structure.ricciFlowParallelGradientConst

/-- The chart-gradient time independence, closed over the proved child. -/
theorem RicciFlow.Bamler.Structure.ricciGradAudit001_pastChartGradientTimeIndependent' :
    RicciFlow.Bamler.Structure.PastChartGradientTimeIndependentStatement' :=
  RicciFlow.Bamler.Structure.pastChartGradientTimeIndependent'_of_child
    RicciFlow.Bamler.Structure.ricciFlowParallelGradientConst

#print axioms RicciFlow.Bamler.Structure.ricciGradAudit001_pastChartGradientTimeIndependent'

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
    "Enlarged", "RadiusFloor", "WindowCurvatureBound", "CurvatureDecay"]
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


#banned_scan RicciFlow.Bamler.Structure.ricciFlowParallelGradientConst
#banned_scan RicciFlow.Bamler.Structure.ricciGradAudit001_pastChartGradientTimeIndependent'
