import RicciFlow.Bamler.Structure.CentredLimitFlatProductComponentP161

/-! Audit (Lane C): child 7b-1 split (`CentredLimitFlatTranslationChartChildren.lean`) and child
(β) proved (`CentredLimitFlatTranslationChartBetaProof.lean`). Axioms and banned-fragment closure
scan, with the regress fragments `Enlarged`, `RadiusFloor`, `WindowCurvatureBound`,
`CurvatureDecay`. The frozen statements carry Prop 16.1 as the binder
`EpsRegCodimTwoDomainStatement`, so that name is an expected hit in statement-level closures;
the `_P161` corollaries (separate file) use the proved `epsRegCodimTwoDomain`, whose own closure
is scanned last. -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.flowOutTranslationChart
#print axioms RicciFlow.Bamler.Structure.centredLimitFlatTranslationChart_of_children
#print axioms RicciFlow.Bamler.Structure.centredLimitFlatTranslationChart_of_translations
#print axioms RicciFlow.Bamler.Structure.centredLimitFlatProductComponent_of_translations
#print axioms RicciFlow.Bamler.Structure.centredLimitFlatComponent_of_fiber_translations
#print axioms RicciFlow.Bamler.Structure.centredLimitFlatProductComponent_P161
#print axioms RicciFlow.Bamler.Structure.centredLimitFlatComponent_P161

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

#banned_scan RicciFlow.Bamler.Structure.flowOutTranslationChart
#banned_scan RicciFlow.Bamler.Structure.centredLimitFlatTranslationChart_of_children
#banned_scan RicciFlow.Bamler.Structure.centredLimitFlatTranslationChart_of_translations
#banned_scan RicciFlow.Bamler.Structure.centredLimitFlatProductComponent_of_translations
#banned_scan RicciFlow.Bamler.Structure.centredLimitFlatComponent_of_fiber_translations
#banned_scan RicciFlow.Bamler.Structure.centredLimitFlatProductComponent_P161
#banned_scan RicciFlow.Bamler.Structure.centredLimitFlatComponent_P161
#banned_scan RicciFlow.Bamler.Structure.epsRegCodimTwoDomain
