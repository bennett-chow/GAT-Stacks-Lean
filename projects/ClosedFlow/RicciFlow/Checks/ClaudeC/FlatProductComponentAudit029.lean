import RicciFlow.Bamler.Structure.CentredLimitWindowLinkKernelFloorProof
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkBallVolumeProof
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkRateDecayProof

/-! Audit (Lane C): child (κ1b-2-i-b) `CentredLimitWindowLinkKernelFloorStatement`, closed in
`CentredLimitWindowLinkKernelFloorProof.lean` over the one open child
`CentredLimitWindowLinkCylinderSubconvergeStatement`
(`CentredLimitWindowLinkKernelFloorChildren.lean`), and the parent (κ1b-2-i) over both floors
with that child as the only open input. Axioms and banned-fragment closure scan, with the
regress fragments `Enlarged`, `RadiusFloor`, `WindowCurvatureBound`, `CurvatureDecay`. -/

set_option linter.style.longLine false

namespace RicciFlow.Bamler.Structure.Audit029

universe u uE

/-- (κ1b-2-i) over the ball-volume floor (proved) and the kernel floor (over its child). -/
theorem rateDecay_of_cylinderSubconverge {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (h1 : CentredLimitWindowLinkCylinderSubconvergeStatement.{u} E) :
    CentredLimitWindowLinkRateDecayStatement.{u} E :=
  centredLimitWindowLinkRateDecay_of_floors centredLimitWindowLinkBallVolume
    (centredLimitWindowLinkKernelFloor_of_cylinderSubconverge h1)

end RicciFlow.Bamler.Structure.Audit029

#print axioms RicciFlow.Bamler.Structure.centredLimitWindowLinkKernelFloor_of_cylinderSubconverge
#print axioms RicciFlow.Bamler.Structure.lkf_kernel_tendsto
#print axioms RicciFlow.Bamler.Structure.lkf_limitKernel_pos
#print axioms RicciFlow.Bamler.Structure.lkf_centred_floor
#print axioms RicciFlow.Bamler.Structure.Audit029.rateDecay_of_cylinderSubconverge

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


#banned_scan RicciFlow.Bamler.Structure.centredLimitWindowLinkKernelFloor_of_cylinderSubconverge
#banned_scan RicciFlow.Bamler.Structure.lkf_kernel_tendsto
#banned_scan RicciFlow.Bamler.Structure.lkf_limitKernel_pos
#banned_scan RicciFlow.Bamler.Structure.lkf_centred_floor
#banned_scan RicciFlow.Bamler.Structure.Audit029.rateDecay_of_cylinderSubconverge
