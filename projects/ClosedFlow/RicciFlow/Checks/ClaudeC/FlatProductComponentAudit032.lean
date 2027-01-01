import RicciFlow.Bamler.Structure.CentredLimitWindowCylinderFloorCaptureProof
import RicciFlow.Bamler.Structure.CentredLimitWindowCylinderCaptureProof
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkWorldlineConvergeProof
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkKernelFloorProof
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkBallVolumeProof
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkRateDecayProof

/-! Audit (Lane C): (κ1b-2-i-b-1-2-a) cylinder-floor capture, closed over the single link
`CentredLimitWindowLinkStepCaptureStatement` (open) with the proved midpoint lemma
`closedSource_exists_half_point`; and the RateDecay chain down to it. Axioms and
banned-fragment closure scan. -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.closedSource_exists_half_point
#print axioms RicciFlow.Bamler.Structure.centredLimitWindowCylinderFloorCapture_of_link

open RicciFlow.Bamler.Structure in
/-- The RateDecay chain over the link child. -/
theorem flatProductComponentAudit032_rateDecay {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hL : CentredLimitWindowLinkStepCaptureStatement.{0} E) :
    CentredLimitWindowLinkRateDecayStatement.{0} E :=
  centredLimitWindowLinkRateDecay_of_floors centredLimitWindowLinkBallVolume
    (centredLimitWindowLinkKernelFloor_of_cylinderSubconverge
      (centredLimitWindowLinkCylinderSubconverge_of_capture
        (centredLimitWindowCylinderCapture_of_floorCapture
          (centredLimitWindowCylinderFloorCapture_of_link hL))))

#print axioms flatProductComponentAudit032_rateDecay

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

#banned_scan RicciFlow.Bamler.Structure.closedSource_exists_half_point
#banned_scan RicciFlow.Bamler.Structure.centredLimitWindowCylinderFloorCapture_of_link
#banned_scan RicciFlow.Bamler.Structure.CentredLimitWindowLinkStepCaptureStatement
#banned_scan flatProductComponentAudit032_rateDecay
