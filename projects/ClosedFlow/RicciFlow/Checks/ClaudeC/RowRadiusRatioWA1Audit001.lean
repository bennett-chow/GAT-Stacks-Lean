import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioOverLocalLower
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioLocalLowerProof
import RicciFlow.Bamler.Structure.WorkingAssumptionOne

/-! Audit (Lane C): the frozen `RowRadiusRatio′` premise is `WorkingAssumptionStatement E 1`,
discharged by `workingAssumptionOne`; constant closure of the discharge scanned. -/

namespace RicciFlow.Bamler.Structure.AuditRatioWA1001

open RicciFlow.Bamler.Structure

universe u uE

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `RowRadiusRatio′` applied to `workingAssumptionOne`: the premise is discharged. -/
theorem rowRadiusRatio'_wa1 {n : ℕ} : WorkingAssumptionStatement.{u} E 1 ∧
    CodimTwoTdrrmRowRadiusRatioStatementGen'.{u} E n :=
  ⟨workingAssumptionOne,
    codimTwoTdrrmRowRadiusRatio'_of_localLower codimTwoTdrrmRatioRadialLocalLower⟩

end RicciFlow.Bamler.Structure.AuditRatioWA1001

#print axioms RicciFlow.Bamler.Structure.workingAssumptionOne
#print axioms RicciFlow.Bamler.Structure.AuditRatioWA1001.rowRadiusRatio'_wa1

open Lean Elab Command in
/-- Scan the constant closure of a declaration for banned fragments; print the hits. -/
elab "#wa1_closure_scan " id:ident : command => do
  let env ← getEnv
  let bad : List String := ["Box210NullEvery", "NashTransfer", "Cor172", "1580", "Gen'_of",
    "RadiusTransfer", "Thm214Nash", "StarCover", "SubseqSmooth", "Thm1528NullEvery",
    "LimitRegularFlat", "LimitRowAlongCapture", "Subconverge", "Cor_RRstar", "sorry",
    "hBoot", "ConeSliceLimit", "FlatLimitScalar", "Prop171Other", "TwoSplitConeLink"]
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

#wa1_closure_scan RicciFlow.Bamler.Structure.workingAssumptionOne
#wa1_closure_scan RicciFlow.Bamler.Structure.AuditRatioWA1001.rowRadiusRatio'_wa1
