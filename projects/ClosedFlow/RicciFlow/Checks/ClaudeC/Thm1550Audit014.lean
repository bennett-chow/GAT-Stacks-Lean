import RicciFlow.Bamler.Structure.Thm1550LineSliceDiffUnderProof

/-! Audit (Lane C): child (b-i) `Thm1550LineSliceDiffUnderStatement` over the two generic children
`RegularSliceVolumeDensityStatement` and `Thm1550LineKernelDerivLocalBoundStatement` (open;
`Thm1550LineSliceDiffUnderChildren.lean`), proved as `thm1550LineSliceDiffUnder_of_children`.
Axioms and banned-fragment closure scan (the fragment `Thm1550` hits every node of this theorem
by name). -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.thm1550LineSliceDiffUnder_of_children
#print axioms RicciFlow.Bamler.Structure.thm1550_contDiff_lineSliceProfileMul
#print axioms RicciFlow.Bamler.Structure.thm1550_lineSliceProfileMul_eventuallyEq_zero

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

#banned_scan RicciFlow.Bamler.Structure.thm1550LineSliceDiffUnder_of_children
#banned_scan RicciFlow.Bamler.Structure.RegularSliceVolumeDensityStatement
#banned_scan RicciFlow.Bamler.Structure.Thm1550LineKernelDerivLocalBoundStatement

-- attribution of the non-`Thm1550` hits (as in `Thm1550Audit013`)
#banned_scan RicciFlow.Bamler.Structure.thm1550LineSliceContinuity
#banned_scan RicciFlow.Bamler.Structure.thm1550LineSliceKernelWindow
#banned_scan RicciFlow.Bamler.Structure.isOpen_regularSlice
