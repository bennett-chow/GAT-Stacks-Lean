import RicciFlow.Bamler.Structure.LimitRowRegularScaleOverPointLimitProved

/-! Audit (Lane C): `PointLimit′` proved outright, and its consumers. The PointLimit′ closure
must not reach `Subconverge′` or its downstream (cycle ban); checked by a separate scan. -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.limitRowRegularScalePointLimit'
#print axioms RicciFlow.Bamler.Structure.limitRowRegularScaleWindowSurvival'
#print axioms RicciFlow.Bamler.Structure.limitRowRegularScaleWindowGlueChart'
#print axioms RicciFlow.Bamler.Structure.limitRowRegularScaleSubconverge'
#print axioms RicciFlow.Bamler.Structure.limitRowRegularScaleLimitPrecompact'
#print axioms RicciFlow.Bamler.Structure.limitRowRegularScaleLimitCompact'
#print axioms RicciFlow.Bamler.Structure.rowSlicePointKernelLimitGen'

open Lean Elab Command in
/-- Scan the constant closure of a declaration for banned fragments; print the hits. -/
elab "#pl_closure_scan " id:ident : command => do
  let env ← getEnv
  let bad : List String := ["Box210NullEvery", "NashTransfer", "Cor172", "1580", "Gen'_of",
    "RadiusTransfer", "Thm214Nash", "StarCover", "SubseqSmooth", "Thm1528NullEvery",
    "LimitRegularFlat", "LimitRowAlongCapture", "Cor_RRstar", "sorry",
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

open Lean Elab Command in
/-- Scan the constant closure of a declaration for banned fragments; print the hits. -/
elab "#pl_cycle_scan " id:ident : command => do
  let env ← getEnv
  let bad : List String := ["Subconverge", "OverPointLimit", "VaryingAssembly", "FromVarying",
    "RowSlicePointKernelBridge", "LimitRowAlongCapture", "WindowStageAssembly"]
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

#pl_closure_scan RicciFlow.Bamler.Structure.limitRowRegularScalePointLimit'
#pl_closure_scan RicciFlow.Bamler.Structure.limitRowRegularScaleWindowSurvival'
#pl_closure_scan RicciFlow.Bamler.Structure.limitRowRegularScaleWindowGlueChart'
#pl_closure_scan RicciFlow.Bamler.Structure.limitRowRegularScaleSubconverge'
#pl_closure_scan RicciFlow.Bamler.Structure.limitRowRegularScaleLimitPrecompact'
#pl_closure_scan RicciFlow.Bamler.Structure.limitRowRegularScaleLimitCompact'
#pl_closure_scan RicciFlow.Bamler.Structure.rowSlicePointKernelLimitGen'
#pl_cycle_scan RicciFlow.Bamler.Structure.limitRowRegularScalePointLimit'
#pl_cycle_scan RicciFlow.Bamler.Structure.limitRowRegularScaleWindowSurvival'
#pl_cycle_scan RicciFlow.Bamler.Structure.limitRowRegularScaleWindowGlueChart'
