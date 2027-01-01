import RicciFlow.Bamler.Structure.LimitRowWorldlineChartCaptureProof
import RicciFlow.Bamler.Structure.LimitRowCylinderImageCaptureProof

/-! Audit (Lane C): child 9a-1b `LimitRowWorldlineChartCaptureStatement`, proved in
`LimitRowWorldlineChartCaptureProof.lean`, and the parent 9a-1 assembled over the proved 9a-1a and
9a-1b. Axioms and banned-fragment closure scan, with the regress fragments `Enlarged`,
`RadiusFloor`, `WindowCurvatureBound`, `CurvatureDecay`. -/

set_option linter.style.longLine false

/-- The frozen child 9a-1, closed over the two proved children. -/
theorem ballCaptureAudit005_closed :
    RicciFlow.Bamler.Structure.LimitRowCylinderImageCaptureStatement.{0}
      (EuclideanSpace ℝ (Fin 4)) :=
  RicciFlow.Bamler.Structure.limitRowCylinderImageCapture_of_children
    RicciFlow.Bamler.Structure.limitRowChartBallCapture
    RicciFlow.Bamler.Structure.limitRowWorldlineChartCapture

#print axioms RicciFlow.Bamler.Structure.limitRowWorldlineChartCapture
#print axioms RicciFlow.Bamler.Structure.wcc_local
#print axioms RicciFlow.Bamler.Structure.wcc_iterate
#print axioms ballCaptureAudit005_closed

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

#banned_scan RicciFlow.Bamler.Structure.limitRowWorldlineChartCapture
#banned_scan ballCaptureAudit005_closed

open Lean Elab Command in
/-- Banned-fragment hits of the closure of the first constant outside the closure of the second. -/
elab "#banned_scan_outside " id:ident ref:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["Box210NullEvery", "thm_2_5", "RadiusTransfer", "NashTransfer",
    "RRstar", "StarCover", "SubseqSmoothSubset", "Thm214Nash", "thm214Nash", "NullEvery",
    "Unif", "LimitRegularFlatGen", "limitRegularFlatGen", "LimitFromStrongSplitting",
    "limitFromStrongSplitting", "Thm1550", "thm1550", "WorkingAssumption", "workingAssumption",
    "EpsRegCodimTwo", "epsRegCodimTwo", "Prop161", "prop161", "WindowNull", "AgeCompat",
    "StaticChart", "WorldlineBackward", "worldlineComplete",
    "Enlarged", "RadiusFloor", "WindowCurvatureBound", "CurvatureDecay"]
  let closure := fun (start : Name) => Id.run do
    let mut seen : NameSet := {}
    let mut stack : Array Name := #[start]
    while h : stack.size > 0 do
      let n := stack.back
      stack := stack.pop
      if seen.contains n then continue
      seen := seen.insert n
      if let some ci := env.find? n then
        for c in ci.getUsedConstantsAsSet do
          unless seen.contains c do stack := stack.push c
    return seen
  let refC := closure ref.getId
  let mut hits : Array Name := #[]
  for n in (closure id.getId).toList do
    let s := n.toString
    if (has s "RicciFlow" || has s "Bamler") && frags.any (has s ·) &&
        !(has s "Uniform") && !(refC.contains n) then hits := hits.push n
  logInfo m!"{id.getId} outside {ref.getId}: banned-fragment hits: {hits.toList}"

#banned_scan_outside ballCaptureAudit005_closed RicciFlow.Bamler.Structure.limitRowRegularStar
