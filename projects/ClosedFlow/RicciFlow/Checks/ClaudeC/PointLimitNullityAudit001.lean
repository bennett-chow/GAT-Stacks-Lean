import RicciFlow.Bamler.Structure.LimitRowRegularScaleOverPointLimitProved

/-! Audit (Lane C): every nullity-type constant in the closures of `PointLimit′` and its
consumers (substrings `Null`, `null`, `Nullity`, `nullity`, `CoverNullity`). -/

set_option linter.style.longLine false

open Lean Elab Command in
/-- List the constants of the closure whose names contain a nullity fragment. -/
elab "#null_scan " id:ident : command => do
  let env ← getEnv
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
    if (has s "Null" || has s "null") && !(has s "Nullable") && !s.startsWith "Mathlib" &&
        (has s "RicciFlow" || has s "Bamler") then hits := hits.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  logInfo m!"{id.getId}: closure {seen.size}; nullity constants: {hits.toList}"

#null_scan RicciFlow.Bamler.Structure.limitRowRegularScalePointLimit'
#null_scan RicciFlow.Bamler.Structure.limitRowRegularScaleSubconverge'
#null_scan RicciFlow.Bamler.Structure.rowSlicePointKernelLimitGen'
