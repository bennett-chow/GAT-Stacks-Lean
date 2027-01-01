import RicciFlow.Bamler.Structure.CentredLimitWindowLinkCylinderSubconvergeProof
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkKernelFloorProof

/-! Audit (Lane C): child (κ1b-2-i-b-1) `CentredLimitWindowLinkCylinderSubconvergeStatement`,
closed in `CentredLimitWindowLinkCylinderSubconvergeProof.lean` over the two open children
`CentredLimitWindowLinkWorldlineConvergeStatement` and `CentredLimitWindowCylinderCaptureStatement`
(`CentredLimitWindowLinkCylinderSubconvergeChildren.lean`), and (κ1b-2-i-b) over those two.
Axioms and banned-fragment closure scan, with the regress fragments `Enlarged`, `RadiusFloor`,
`WindowCurvatureBound`, `CurvatureDecay`. -/

set_option linter.style.longLine false

namespace RicciFlow.Bamler.Structure.Audit030

universe u uE

/-- (κ1b-2-i-b) over the two cylinder-subconvergence children. -/
theorem kernelFloor_of_cylinderChildren {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (h1 : CentredLimitWindowLinkWorldlineConvergeStatement.{u} E)
    (h2 : CentredLimitWindowCylinderCaptureStatement.{u} E) :
    CentredLimitWindowLinkKernelFloorStatement.{u} E :=
  centredLimitWindowLinkKernelFloor_of_cylinderSubconverge
    (centredLimitWindowLinkCylinderSubconverge_of_children h1 h2)

end RicciFlow.Bamler.Structure.Audit030

#print axioms RicciFlow.Bamler.Structure.centredLimitWindowLinkCylinderSubconverge_of_children
#print axioms RicciFlow.Bamler.Structure.centredLimitPointsConverge_tendsto_time
#print axioms RicciFlow.Bamler.Structure.Audit030.kernelFloor_of_cylinderChildren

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



#banned_scan RicciFlow.Bamler.Structure.centredLimitWindowLinkCylinderSubconverge_of_children
#banned_scan RicciFlow.Bamler.Structure.centredLimitPointsConverge_tendsto_time
#banned_scan RicciFlow.Bamler.Structure.CentredLimitWindowLinkWorldlineConvergeStatement
#banned_scan RicciFlow.Bamler.Structure.CentredLimitWindowCylinderCaptureStatement
#banned_scan RicciFlow.Bamler.Structure.Audit030.kernelFloor_of_cylinderChildren
