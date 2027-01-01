import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowBaseProof

/-! Audit (Lane C): `L1` (`LimitRowRegularScaleWindowBaseStatement'`) over the `P*` capture child
`LimitRowWindowBasePStarCaptureStatement`: axioms, constant-closure scan, import scan. -/

#print axioms RicciFlow.Bamler.Structure.limitRowRegularScaleWindowBase'_of_pstarCapture

open Lean Elab Command in
/-- Scan the constant closure of a declaration and the import closure for fragments. -/
elab "#pstar_closure_scan3 " id:ident : command => do
  let env ← getEnv
  let bad : List String := ["Box210NullEvery", "NashTransfer", "Cor172", "1580",
    "RadiusTransfer", "Thm214Nash", "LimitRegularFlat", "sorry",
    "LimitRowRegularScaleSubconverge", "OverPointLimit", "VaryingAssembly", "FromVarying",
    "RowSlicePointKernelBridge", "LimitRowRegularScaleWindowStage", "DensityBridge",
    "LimitRowAlongCapture"]
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[id.getId]
  let mut hits : Array Name := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if bad.any (has n.toString) then hits := hits.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  let imps := env.header.moduleNames.toList.filter (fun m => bad.any (has m.toString))
  logInfo m!"closure size {seen.size}; name hits: {hits.toList}; import hits: {imps}"

#pstar_closure_scan3 RicciFlow.Bamler.Structure.limitRowRegularScaleWindowBase'_of_pstarCapture
