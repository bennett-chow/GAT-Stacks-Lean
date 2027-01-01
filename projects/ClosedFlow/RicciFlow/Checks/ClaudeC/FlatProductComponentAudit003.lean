import RicciFlow.Bamler.Structure.CentredLimitFlatTranslationSliceChildren

/-! Audit (Lane C): child 7b-1(α) split (`CentredLimitFlatTranslationSliceChildren.lean`). The
parent `centredLimitFlatTranslationSlice_of_children` over six named open children, and the
proved window-component leaves. Axioms and banned-fragment closure scan, with the regress
fragments `Enlarged`, `RadiusFloor`, `WindowCurvatureBound`, `CurvatureDecay`. The child
statements (α2a), (α3a) carry Prop 16.1 as the binder `EpsRegCodimTwoDomainStatement`, an
expected hit in statement-level closures only. -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.centredLimitFlatTranslationSlice_of_children
#print axioms RicciFlow.Bamler.Structure.isOpen_windowSlicePoints
#print axioms RicciFlow.Bamler.Structure.windowCentrePoint_mem
#print axioms RicciFlow.Bamler.Structure.windowSliceComponent_subset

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

#banned_scan RicciFlow.Bamler.Structure.centredLimitFlatTranslationSlice_of_children
#banned_scan RicciFlow.Bamler.Structure.isOpen_windowSlicePoints
#banned_scan RicciFlow.Bamler.Structure.windowCentrePoint_mem
#banned_scan RicciFlow.Bamler.Structure.windowSliceComponent_subset
#banned_scan RicciFlow.Bamler.Structure.CentredLimitWindowCoordinateStatement
#banned_scan RicciFlow.Bamler.Structure.CentredLimitWindowGradientLinesStatement
#banned_scan RicciFlow.Bamler.Structure.ParallelGradientTranslationStatement
#banned_scan RicciFlow.Bamler.Structure.OrthonormalGradientLipschitzStatement
#banned_scan RicciFlow.Bamler.Structure.CentredLimitWindowFiberOriginStatement
#banned_scan RicciFlow.Bamler.Structure.CentredLimitWindowFiberCompactStatement
