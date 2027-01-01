import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsTransferProof

/-! Audit (Lane C): `AgeCompat` / `StaticChart` / `WorldlineBackward` / `worldlineComplete`
constants in the closures of the SameCharts Coord and Radial transfers. -/

set_option linter.style.longLine false

open Lean Elab Command in
/-- List the project constants of the closure whose names contain a worldline fragment. -/
elab "#worldline_scan " id:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["AgeCompat", "ageCompat", "StaticChart", "staticChart",
    "WorldlineBackward", "worldlineBackward", "WorldlineComplete", "worldlineComplete"]
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[id.getId]
  let mut hits : Array Name := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let s := n.toString
    if (has s "RicciFlow" || has s "Bamler") && frags.any (has s ·) then hits := hits.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  logInfo m!"{id.getId}: closure {seen.size}; worldline-fragment hits: {hits.toList}"

#worldline_scan RicciFlow.Bamler.Structure.codimTwoConeSameChartsCoordTransfer_of_capture
#worldline_scan RicciFlow.Bamler.Structure.codimTwoConeSameChartsRadialTransfer_of_capture
