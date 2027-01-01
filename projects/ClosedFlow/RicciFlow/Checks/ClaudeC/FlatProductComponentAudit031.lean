import RicciFlow.Bamler.Structure.CentredLimitWindowLinkWorldlineConvergeProof
import RicciFlow.Bamler.Structure.CentredLimitWindowCylinderCaptureProof

/-! Audit (Lane C): (κ1b-2-i-b-1) cylinder subconvergence. Child 1 is proved with the limit time
`s∞ < -1/2` (`centredLimitWindowLinkWorldlineConverge'`), and the parent recloses over it and
the cylinder capture (`centredLimitWindowLinkCylinderSubconverge_of_capture`). The cylinder
capture is closed over `CentredLimitWindowCylinderFloorCaptureStatement` (open) with the proved
floor adapter `cylinderBackwardCurvatureScale`. Axioms and banned-fragment closure scan. -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.centredLimitWindowLinkWorldlineConverge'
#print axioms RicciFlow.Bamler.Structure.centredLimitWindowLinkCylinderSubconverge_of_capture
#print axioms RicciFlow.Bamler.Structure.cylinderBackwardCurvatureScale
#print axioms RicciFlow.Bamler.Structure.centredLimitWindowCylinderCapture_of_floorCapture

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

#banned_scan RicciFlow.Bamler.Structure.centredLimitWindowLinkWorldlineConverge'
#banned_scan RicciFlow.Bamler.Structure.centredLimitWindowLinkCylinderSubconverge_of_capture
#banned_scan RicciFlow.Bamler.Structure.cylinderBackwardCurvatureScale
#banned_scan RicciFlow.Bamler.Structure.centredLimitWindowCylinderCapture_of_floorCapture
