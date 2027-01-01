/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowStageRowCaptureProof

/-! Declaration-level closure check (copy of `#lrwgc_closure` from
`WindowGlueChartSurvivalAudit001.lean`, renamed `#lrsrc_closure`) and axioms for the reduction of
`L4a′-S⁺` to its children and the proved stage continuity child. -/

open Lean Elab Command

/-- Modules of constants reachable from `n` that match one of the patterns. -/
partial def lrsrcClosureModules (env : Environment) (n : Name) (pats : List String) :
    Array (Name × Name) := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[n]
  let mut out : Array (Name × Name) := #[]
  while h : todo.size > 0 do
    let c := todo.back
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some ci := env.find? c then
      if let some idx := env.getModuleIdxFor? c then
        let m := env.header.moduleNames[idx.toNat]!
        if pats.any (fun p => (m.toString.splitOn p).length > 1) then
          out := out.push (c, m)
      for d in ci.getUsedConstantsAsSet.toList do
        unless seen.contains d do todo := todo.push d
  return out

elab "#lrsrc_closure " id:ident : command => do
  let env ← getEnv
  let n ← liftCoreM (realizeGlobalConstNoOverload id)
  let pats := ["AlongCapture", "Subconverge", "OverPointLimit", "VaryingAssembly", "FromVarying",
    "RowSlicePointKernel", "Box210NullEvery", "NashTransfer", "RadiusTransfer", "StarCover",
    "Thm1528NullEvery", "Cor172", "CentredSplit", "WeakBckwds", "ConeLimitCentred",
    "LimitRowRegularScalePointLimitProof", "LimitRowRegularScalePointKernelProof",
    "LimitRowRegularScaleStatements"]
  let out := lrsrcClosureModules env n pats
  let mods := (out.map (·.2)).toList.eraseDups
  let sample := (out.toList.map (·.1)).filter fun c =>
    !((c.toString.splitOn "Statement").length > 1)
  logInfo m!"{n}: {out.size} flagged constants; modules {mods}; sample {sample}"

/-- Whether `n` reaches one of the named constants. -/
partial def lrsrcReaches (env : Environment) (n : Name) (targets : List Name) : List Name :=
  Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[n]
  let mut hits : List Name := []
  while h : todo.size > 0 do
    let c := todo.back
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if targets.contains c then hits := c :: hits
    if let some ci := env.find? c then
      for d in ci.getUsedConstantsAsSet.toList do
        unless seen.contains d do todo := todo.push d
  return hits

elab "#lrsrc_reaches " id:ident : command => do
  let env ← getEnv
  let n ← liftCoreM (realizeGlobalConstNoOverload id)
  let targets := [`RicciFlow.Bamler.Structure.selbr_window_rows_thm924,
    `Bamler.MetricFlow.SmoothConvergence.thm924,
    `RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowSurvivalStatement']
  logInfo m!"{n}: reaches banned {lrsrcReaches env n targets}"

open RicciFlow.Bamler.Structure

#lrsrc_closure limitRowRegularScaleWindowStageRowCaptureNbhd'_of_children
#lrsrc_closure limitRowRegularScaleWindowStageRowCaptureNbhd'_of_three
#lrsrc_closure parabolicStageChartEDist
#lrsrc_reaches limitRowRegularScaleWindowStageRowCaptureNbhd'_of_three
#lrsrc_reaches parabolicStageChartEDist

#print axioms limitRowRegularScaleWindowStageRowCaptureNbhd'_of_children
#print axioms limitRowRegularScaleWindowStageRowCaptureNbhd'_of_three
#print axioms parabolicStageChartEDist
#print axioms lrsrc_stage_pointConvergesWithin
