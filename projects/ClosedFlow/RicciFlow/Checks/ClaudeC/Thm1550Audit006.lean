import RicciFlow.Bamler.Structure.Thm1550RowDoubleWeakTieProof
import RicciFlow.Bamler.Structure.Thm1550KernelPointwiseOfDoubleWeakProof
import RicciFlow.Bamler.Structure.RicciFlowHeatHessianEnergyProof

/-! Audit (Lane C): children of `thm1550KernelWeakTranslation_of_children`
(`Thm1550KernelWeakTranslationChildren.lean`): `Thm1550RowDoubleWeakTieStatement`,
`Thm1550KernelPointwiseOfDoubleWeakStatement` (proved) and `RicciFlowHeatHessianDefectStatement`
(over the open children `HeatKernelDuhamelL1Statement`, `RicciFlowHeatHessianBochnerStatement`).
Axioms and banned-fragment closure scan; `limitRowRegularStar` for comparison. -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.thm1550RowDoubleWeakTie
#print axioms RicciFlow.Bamler.Structure.thm1550KernelPointwiseOfDoubleWeak
#print axioms RicciFlow.Bamler.Structure.ricciFlowHeatHessianDefect_of_children
#print axioms RicciFlow.Bamler.Structure.heatHessianPairGreen
#print axioms RicciFlow.Bamler.Structure.ricciFlowHeatHessianEnergy
#print axioms RicciFlow.Bamler.Structure.ricciFlowHeatHessianDefect_of_duhamel_bochner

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


#banned_scan RicciFlow.Bamler.Structure.thm1550RowDoubleWeakTie
#banned_scan RicciFlow.Bamler.Structure.limitRowRegularStar
#banned_scan RicciFlow.Bamler.Structure.thm1550KernelPointwiseOfDoubleWeak
#banned_scan RicciFlow.Bamler.Structure.ricciFlowHeatHessianDefect_of_duhamel_bochner
