import RicciFlow.Bamler.Structure.LimitRowWindowBasePStarCapture

/-! Audit (Lane C): the `P*` capture child `LimitRowWindowBasePStarCaptureStatement`
(`limitRowWindowBasePStarCapture`) and its tools: axioms, constant-closure scan, import scan. -/

#print axioms RicciFlow.Bamler.Structure.limitRowWindowBasePStarCapture
#print axioms RicciFlow.Bamler.Structure.limitRowRegularScaleWindowBase'
#print axioms RicciFlow.Bamler.Structure.pstarCap_exists_point_lintegral_edist_le
#print axioms RicciFlow.Bamler.Structure.pstarCap_wassersteinOnePrimal_chain
#print axioms RicciFlow.Bamler.Structure.pstarCap_conjugate_kernel_le
#print axioms RicciFlow.Bamler.Structure.pstarCap_exists_good_time
#print axioms RicciFlow.Bamler.Structure.Setting.pstarCap_exists_pointConvergesWithin_extend_time

open Lean Elab Command in
/-- Scan the constant closure of a declaration and the import closure for fragments. -/
elab "#pcs1 " id:ident : command => do
  let env ← getEnv
  let bad : List String := ["Box210NullEvery", "NashTransfer", "Cor172", "1580",
    "RadiusTransfer", "Thm214Nash", "LimitRegularFlat", "sorry", "bamStruct_thm_2_5",
    "Cor_RRstar_RR", "StarCover", "SubseqSmoothSubset", "Thm1528NullEvery",
    "CodimTwoLimitRegularFlatGen",
    "LimitRowRegularScaleSubconverge", "OverPointLimit", "VaryingAssembly", "FromVarying",
    "RowSlicePointKernelBridge", "LimitRowRegularScaleWindowStage", "WindowStage",
    "DensityBridge", "LimitRowAlongCapture"]
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[id.getId]
  let mut hits : Array Name := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let unif := n.components.any (fun c => c.toString.endsWith "Unif")
    if bad.any (has n.toString) || unif then hits := hits.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  let imps := env.header.moduleNames.toList.filter (fun m => bad.any (has m.toString))
  logInfo m!"closure size {seen.size}; name hits: {hits.toList}; import hits: {imps}"

#pcs1 RicciFlow.Bamler.Structure.limitRowWindowBasePStarCapture
#pcs1 RicciFlow.Bamler.Structure.limitRowRegularScaleWindowBase'
#pcs1 RicciFlow.Bamler.Structure.pstarCap_exists_point_lintegral_edist_le
#pcs1 RicciFlow.Bamler.Structure.pstarCap_wassersteinOnePrimal_chain
#pcs1 RicciFlow.Bamler.Structure.pstarCap_conjugate_kernel_le
#pcs1 RicciFlow.Bamler.Structure.pstarCap_exists_good_time
#pcs1 RicciFlow.Bamler.Structure.Setting.pstarCap_exists_pointConvergesWithin_extend_time
