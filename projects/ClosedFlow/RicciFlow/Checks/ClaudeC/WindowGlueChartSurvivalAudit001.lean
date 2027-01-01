/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowGlueChartProof
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowSurvivalProof

/-! Declaration-level closure check (copy of `#lrws_closure` from `GlueTendstoClosure001.lean`)
for the `L4a″` and `L3` reductions. -/

open Lean Elab Command

/-- Modules of constants reachable from `n` that match one of the patterns. -/
partial def lrwgcClosureModules (env : Environment) (n : Name) (pats : List String) :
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

elab "#lrwgc_closure " id:ident : command => do
  let env ← getEnv
  let n ← liftCoreM (realizeGlobalConstNoOverload id)
  let pats := ["AlongCapture", "Subconverge", "OverPointLimit", "VaryingAssembly", "FromVarying",
    "RowSlicePointKernel", "Box210NullEvery", "NashTransfer", "RadiusTransfer", "StarCover",
    "Thm1528NullEvery", "Cor172", "CentredSplit", "WeakBckwds", "ConeLimitCentred",
    "LimitRowRegularScalePointLimitProof", "LimitRowRegularScalePointKernelProof",
    "LimitRowRegularScaleStatements"]
  let out := lrwgcClosureModules env n pats
  let mods := (out.map (·.2)).toList.eraseDups
  let sample := (out.toList.map (·.1)).filter fun c =>
    !((c.toString.splitOn "Statement").length > 1)
  logInfo m!"{n}: {out.size} flagged constants; modules {mods}; sample {sample}"

open RicciFlow.Bamler.Structure

#lrwgc_closure limitRowRegularScaleWindowGlueChart'_of_stageRowCaptureNbhd
#lrwgc_closure limitRowRegularScaleWindowSurvival'_of_density

#print axioms limitRowRegularScaleWindowGlueChart'_of_stageRowCaptureNbhd
#print axioms limitRowRegularScaleWindowSurvival'_of_density
