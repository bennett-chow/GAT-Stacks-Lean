import RicciFlow.Bamler.Structure.WeakBckwdsDevFinalWindowShiProof

/-! Audit (Lane C): child 4b `WeakBckwdsDevFinalWindowShiStatement` over the open child 4b-P1
(`WeakBckwdsDevFinalWindowSliceCaptureStatement`), with the proved leaves 4b-S
(`closedRowShiTimeLipschitz`), 4b-P2 (`closedRowBallForward`) and the two-sided derivative
bound. Axioms and banned-fragment closure scan, with the regress fragments `Enlarged`,
`RadiusFloor`, `WindowCurvatureBound`, `CurvatureDecay`. -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.weakBckwdsDevFinalWindowShi_of_sliceCapture
#print axioms RicciFlow.Bamler.Structure.weakBckwdsDevForwardSlabFinalWindow_of_initialGeometry_sliceCapture
#print axioms RicciFlow.Bamler.Structure.weakBckwdsDevFinalWindowShi_of_children
#print axioms RicciFlow.Bamler.Structure.weakBckwdsDevFinalWindowParabolicBall_of_sliceCapture
#print axioms RicciFlow.Bamler.Structure.closedRowShiTimeLipschitz
#print axioms RicciFlow.Bamler.Structure.closedRowBallForward
#print axioms RicciFlow.Bamler.Structure.finalWindowShi_rmNormSq_hasDerivAt_abs_le
#print axioms RicciFlow.Bamler.Structure.finalWindowShi_sqrt_le_of_hasDerivAt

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

#banned_scan RicciFlow.Bamler.Structure.weakBckwdsDevFinalWindowShi_of_sliceCapture
#banned_scan RicciFlow.Bamler.Structure.weakBckwdsDevForwardSlabFinalWindow_of_initialGeometry_sliceCapture
#banned_scan RicciFlow.Bamler.Structure.closedRowShiTimeLipschitz
#banned_scan RicciFlow.Bamler.Structure.closedRowBallForward
