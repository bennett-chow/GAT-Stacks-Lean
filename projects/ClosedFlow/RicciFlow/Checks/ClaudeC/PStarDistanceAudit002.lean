import RicciFlow.Bamler.Structure.LimitRowWindowPStarDistanceFloor

/-! Audit (Lane C): `limitRowWindowPStarDistance` (`P* ⊆ P` on a limit row, distance at the
time of `q`): axioms, a scan of its constant closure, and a scan of the import closure of its
module for the cycle-banned and frontier modules. -/

#print axioms RicciFlow.Bamler.Structure.limitRowWindowPStarDistance
#print axioms RicciFlow.Bamler.Structure.limitRowWindowPStarDistance_of_regularScaleFloor'

open Lean Elab Command in
/-- Scan the constant closure of a declaration and the whole import closure for fragments. -/
elab "#pstar_closure_scan2 " id:ident : command => do
  let env ← getEnv
  let bad : List String := ["Box210NullEvery", "NashTransfer", "Cor172", "1580",
    "hBoot", "hFlatG", "hConeLimG", "hCharts", "hOther", "hnash", "RadiusTransfer",
    "Thm214Nash", "LimitRegularFlat", "sorry", "LimitRowRegularScaleSubconverge",
    "OverPointLimit", "VaryingAssembly", "FromVarying", "RowSlicePointKernelBridge",
    "LimitRowRegularScaleWindowStage"]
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
  logInfo m!"closure size {seen.size}; name hits: {hits.toList}; \
    imported modules {env.header.moduleNames.size}; import hits: {imps}"

#pstar_closure_scan2 RicciFlow.Bamler.Structure.limitRowWindowPStarDistance
#pstar_closure_scan2 RicciFlow.Bamler.Structure.limitRowWindowPStarDistance_of_regularScaleFloor'
