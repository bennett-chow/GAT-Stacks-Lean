/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowGlueCapture

/-! Declaration-level closure check for `limitRowGlueLocalTendsto`: the modules of all constants
reachable from its type and value whose module names match the cycle-ban and frontier screens. -/

open Lean Elab Command

/-- Modules of constants reachable from `n` that match one of the patterns. -/
partial def lrwsClosureModules (env : Environment) (n : Name) (pats : List String) :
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

elab "#lrws_closure " id:ident : command => do
  let env ← getEnv
  let n := id.getId
  let pats := ["AlongCapture", "Subconverge", "OverPointLimit", "VaryingAssembly", "FromVarying",
    "RowSlicePointKernel", "Box210NullEvery", "NashTransfer", "RadiusTransfer", "StarCover",
    "Thm1528NullEvery", "Cor172", "CentredSplit", "WeakBckwds", "ConeLimitCentred",
    "LimitRowRegularScalePointLimitProof", "LimitRowRegularScalePointKernelProof",
    "LimitRowRegularScaleStatements"]
  let out := lrwsClosureModules env n pats
  let mods := (out.map (·.2)).toList.eraseDups
  let sample := (out.toList.map (·.1)).filter fun c =>
    !((c.toString.splitOn "Statement").length > 1)
  logInfo m!"{n}: {out.size} flagged constants; modules {mods}; sample {sample}"

#lrws_closure RicciFlow.Bamler.Structure.limitRowGlueLocalTendsto
#lrws_closure RicciFlow.Bamler.Structure.limitRowGlueLocalDensity
#lrws_closure RicciFlow.Bamler.Structure.limitRowRegularScalePointLimit'_of_glueChildren

#print axioms RicciFlow.Bamler.Structure.limitRowGlueLocalTendsto
#print axioms RicciFlow.Bamler.Structure.lrgc_transport
#print axioms RicciFlow.Bamler.Structure.limitRowRegularScalePointLimitLocal'_of_fullCapture
#print axioms RicciFlow.Bamler.Structure.limitRowRegularScaleFullCapture'_of_children
#print axioms RicciFlow.Bamler.Structure.limitRowRegularScalePointLimit'_of_glueChildren
