import RicciFlow.Bamler.Structure.HKCorPSubPvarBProof

/-! Audit (Lane C): the consumed declaration `hkCorPSubPvarB` (`Cor_P_sub_Pvar`(b), `A = 2`,
`T^± = 2`): axioms, direct constants, and a scan of its transitive constant closure and of
the modules of that closure for frontier fragments. -/

#print axioms RicciFlow.Bamler.Structure.hkCorPSubPvarB
#print axioms RicciFlow.Bamler.Transport.transport_subset_ordinary_on_of_continuous_threshold

open Lean Elab Command in
/-- Scan the transitive constant closure of a declaration (names and modules) for forbidden
fragments, and list its direct constants. -/
elab "#pstar_closure_scan1 " id:ident : command => do
  let env ← getEnv
  let bad : List String := ["Box210NullEvery", "NashTransfer", "Cor172", "1580", "Unif",
    "hBoot", "hFlatG", "hConeLimG", "hLim", "hCharts", "hOther", "hnash", "RadiusTransfer",
    "Thm214Nash", "LimitRegularFlat", "sorry", "LimitRowRegularScaleSubconverge",
    "OverPointLimit", "VaryingAssembly", "FromVarying", "RowSlicePointKernelBridge"]
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[id.getId]
  let mut hits : Array Name := #[]
  let mut mods : NameSet := {}
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if bad.any (has n.toString) then hits := hits.push n
    if let some idx := env.getModuleIdxFor? n then
      mods := mods.insert (env.header.moduleNames[idx.toNat]!)
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  let modHits := mods.toList.filter (fun m => bad.any (has m.toString))
  let direct := match env.find? id.getId with
    | some ci => ci.getUsedConstantsAsSet.toList
    | none => []
  logInfo m!"closure size {seen.size}; modules {mods.size}; name hits: {hits.toList}; \
    module hits: {modHits}; direct constants: {direct}"

#pstar_closure_scan1 RicciFlow.Bamler.Structure.hkCorPSubPvarB
