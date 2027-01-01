import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioLocalLowerProof
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioOverLocalLower

/-! Audit: the radial local lower bound proved, and RowRadiusRatio′ closed over it. -/

universe u uE

namespace RicciFlow.Bamler.Structure.AuditLocalLower001

open RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- RowRadiusRatio′ with its last leaf filled. -/
theorem rowRadiusRatio'_closed {n : ℕ} : CodimTwoTdrrmRowRadiusRatioStatementGen'.{u} E n :=
  codimTwoTdrrmRowRadiusRatio'_of_localLower codimTwoTdrrmRatioRadialLocalLower

end RicciFlow.Bamler.Structure.AuditLocalLower001

#print axioms RicciFlow.Bamler.Structure.codimTwoTdrrmRatioRadialLocalLower
#print axioms RicciFlow.Bamler.Structure.AuditLocalLower001.rowRadiusRatio'_closed

open Lean Elab Command in
/-- Scan the transitive constant closure of a declaration for forbidden name fragments. -/
elab "#ratio_closure_scan_ll1 " id:ident : command => do
  let env ← getEnv
  let bad : List String := ["RowSplit", "RowRadiusStatementGen", "RowRadius_of_children",
    "QBound", "Box210NullEvery", "bamStruct_thm_2_5", "RadiusTransfer", "NashTransfer",
    "Cor_RRstar_RR", "StarCover", "SubseqSmoothSubset", "Thm1528NullEvery", "Thm214Nash",
    "Unif", "hLim", "CentredSplitStatic", "WeakBckwds", "Cor172", "LimitRegularFlat",
    "SliceScalarFlat", "EntropyFloor", "hnash", "Frontier", "frontier", "sorry"]
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[id.getId]
  let mut hits : Array Name := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let s := n.toString
    if bad.any (fun b => (s.splitOn b).length > 1) then hits := hits.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  logInfo m!"closure size {seen.size}; forbidden-fragment hits: {hits.toList}"

#ratio_closure_scan_ll1 RicciFlow.Bamler.Structure.codimTwoTdrrmRatioRadialLocalLower
#ratio_closure_scan_ll1 RicciFlow.Bamler.Structure.AuditLocalLower001.rowRadiusRatio'_closed
