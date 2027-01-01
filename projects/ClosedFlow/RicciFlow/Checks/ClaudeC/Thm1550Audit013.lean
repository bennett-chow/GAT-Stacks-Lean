import RicciFlow.Bamler.Structure.Thm1550LineSliceContinuityProof
import RicciFlow.Bamler.Structure.Thm1550LineSliceGreenBoundChildren

/-! Audit (Lane C): child (a) `Thm1550LineSliceContinuityStatement` proved
(`thm1550LineSliceContinuity`), and child (b) `Thm1550LineSliceGreenBoundStatement` over children
(b-i) `Thm1550LineSliceDiffUnderStatement` and (b-ii) `Thm1550LineSliceGreenIdentityStatement`
(open; `thm1550LineSliceGreenBound_of_children`). Axioms and banned-fragment closure scan (the
fragment `Thm1550` hits every node of this theorem by name). -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.thm1550LineSliceContinuity
#print axioms RicciFlow.Bamler.Structure.thm1550_continuousWithinAt_integral_of_compact
#print axioms RicciFlow.Bamler.Structure.thm1550_continuousAt_kernel_pair
#print axioms RicciFlow.Bamler.Structure.thm1550LineSliceGreenBound_of_children
#print axioms RicciFlow.Bamler.Structure.thm1550_abs_lineSliceProfile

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


#banned_scan RicciFlow.Bamler.Structure.thm1550LineSliceContinuity
#banned_scan RicciFlow.Bamler.Structure.thm1550_continuousWithinAt_integral_of_compact
#banned_scan RicciFlow.Bamler.Structure.thm1550_continuousAt_kernel_pair
#banned_scan RicciFlow.Bamler.Structure.thm1550LineSliceGreenBound_of_children
#banned_scan RicciFlow.Bamler.Structure.thm1550_abs_lineSliceProfile

-- attribution of the non-`Thm1550` hits of `thm1550LineSliceContinuity`
#banned_scan RicciFlow.Bamler.Structure.thm1550LineSliceKernelWindow
#banned_scan RicciFlow.Bamler.Structure.isOpen_regularSlice
