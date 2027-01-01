import RicciFlow.Bamler.Structure.ParabolicStageBallCapture
import RicciFlow.Bamler.Structure.LimitRowWindowStageRowBall
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowStageRowCaptureRows

/-! Audit (Lane C): the two last children of `L4a′-S⁺`, `ParabolicStageBallCaptureStatement`
(`parabolicStageBallCapture`) and `LimitRowWindowStageRowBallStatement'`
(`limitRowWindowStageRowBall`), and `L4a′-S⁺` itself over them
(`limitRowRegularScaleWindowStageRowCaptureNbhd'_of_two`): axioms and constant closures,
scanned for the banned, cycle and frontier name fragments. -/

namespace RicciFlow.Bamler.Structure.StageRowChildrenAudit001

universe u uE

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `L4a′-S⁺`, assembled from the two filled children (audit only). -/
theorem sPlus : LimitRowRegularScaleWindowStageRowCaptureNbhdStatement'.{u} E :=
  limitRowRegularScaleWindowStageRowCaptureNbhd'_of_two limitRowWindowStageRowBall
    parabolicStageBallCapture

end RicciFlow.Bamler.Structure.StageRowChildrenAudit001

#print axioms RicciFlow.Bamler.Structure.parabolicStageBallCapture
#print axioms RicciFlow.Bamler.Structure.limitRowWindowStageRowBall
#print axioms RicciFlow.Bamler.Structure.StageRowChildrenAudit001.sPlus

open Lean Elab Command in
/-- Scan the constant closure of a declaration for banned fragments; print the hits. -/
elab "#stage_row_children_closure_scan " id:ident : command => do
  let env ← getEnv
  let bad : List String := ["Box210NullEvery", "NashTransfer", "Cor172", "1580", "Gen'_of",
    "RadiusTransfer", "Thm214Nash", "StarCover", "SubseqSmooth", "Thm1528NullEvery",
    "LimitRegularFlat", "LimitRowAlongCapture", "Subconverge", "Cor_RRstar", "sorry",
    "hBoot", "ConeSliceLimit", "FlatLimitScalar", "Prop171Other", "TwoSplitConeLink",
    "bamStruct_thm_2_5", "OverPointLimit", "VaryingAssembly", "FromVarying",
    "RowSlicePointKernelBridge", "PointLimit'", "RRstar", "NullEvery"]
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[id.getId]
  let mut hits : Array Name := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let s := n.toString
    let unif := has s "Unif" && !(has s "Uniform") && !(has s "UnifEigen") && !(has s "UnifLoc")
    if bad.any (has s) || unif then hits := hits.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  logInfo m!"{id.getId}: closure size {seen.size}; name hits: {hits.toList}"

#stage_row_children_closure_scan RicciFlow.Bamler.Structure.parabolicStageBallCapture
#stage_row_children_closure_scan RicciFlow.Bamler.Structure.limitRowWindowStageRowBall
#stage_row_children_closure_scan RicciFlow.Bamler.Structure.StageRowChildrenAudit001.sPlus
