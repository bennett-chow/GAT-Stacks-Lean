import RicciFlow.Bamler.Structure.CodimTwoConeSliceLimitSingleAge
import RicciFlow.Bamler.Structure.CodimTwoConeDataGoodAge

/-! Audit (Lane C): `KernelWeakLeft` / `RowTranslation` constants in the single-age closures. -/

open Lean Elab Command in
/-- List the closure constants whose names contain `WeakLeft`, `weakLeft` or `RowTranslation`. -/
elab "#weakleft_scan " id:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["WeakLeft", "weakLeft", "RowTranslation", "rowTranslation"]
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[id.getId]
  let mut hits : Array Name := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if frags.any (has n.toString ·) then hits := hits.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  logInfo m!"{id.getId}: closure {seen.size}; hits: {hits.toList}"

#weakleft_scan RicciFlow.Bamler.Structure.codimTwoConeSliceLimitGen_of_singleAge
#weakleft_scan RicciFlow.Bamler.Structure.codimTwoRegularSliceConeDataGoodAge_of_along
#weakleft_scan RicciFlow.Bamler.Structure.codimTwoBadRowSliceNonempty_of_singularNull
