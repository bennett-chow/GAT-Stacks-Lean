import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioKernelCentre

/-! Audit: the integrability child proved, kernel concentration over centre proximity, and
RowRadiusRatio′ over centre proximity and the local lower bound. -/

#print axioms RicciFlow.Bamler.Structure.codimTwoTdrrmRatioRadialIntegrable
#print axioms RicciFlow.Bamler.Structure.codimTwoTdrrmRatioKernelConcentration_of_centre
#print axioms RicciFlow.Bamler.Structure.codimTwoTdrrmRowRadiusRatio'_of_centre_localLower

open Lean Elab Command in
/-- Scan the transitive constant closure of a declaration for forbidden name fragments. -/
elab "#ratio_closure_scan5 " id:ident : command => do
  let env ← getEnv
  let bad : List String := ["RowSplit", "RowRadiusStatementGen", "RowRadius_of_children",
    "QBound", "Box210NullEvery", "bamStruct_thm_2_5", "RadiusTransfer", "NashTransfer",
    "Cor_RRstar_RR", "StarCover", "SubseqSmoothSubset", "Thm1528NullEvery", "Thm214Nash",
    "Unif", "hLim", "CentredSplitStatic", "WeakBckwds", "Cor172", "LimitRegularFlat",
    "SliceScalarFlat", "sorry"]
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

#ratio_closure_scan5 RicciFlow.Bamler.Structure.codimTwoTdrrmRowRadiusRatio'_of_centre_localLower
