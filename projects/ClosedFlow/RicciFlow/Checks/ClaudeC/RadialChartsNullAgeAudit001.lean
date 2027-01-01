import RicciFlow.Bamler.Structure.CodimTwoConeRadialChartsNullAgeProof

/-! Audit (Lane C): axioms, banned-fragment scan (elab of `AlongBannedScanAudit001.lean`) and
worldline scan (elab of `SameChartsWorldlineScanAudit001.lean`, plus `ForwardReach` and
`SameCharts`) for the radial cone charts at a null age. -/

set_option linter.style.longLine false

open Lean Elab Command in
/-- List the project constants of the closure whose names contain a banned fragment. -/
elab "#banned_scan " id:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["Box210NullEvery", "thm_2_5", "RadiusTransfer", "NashTransfer",
    "RRstar", "StarCover", "SubseqSmoothSubset", "Thm214Nash", "thm214Nash", "NullEvery",
    "Unif", "LimitRegularFlatGen", "limitRegularFlatGen", "LimitFromStrongSplitting",
    "limitFromStrongSplitting", "Thm1550", "thm1550", "WorkingAssumption", "workingAssumption",
    "EpsRegCodimTwo", "epsRegCodimTwo", "Prop161", "prop161", "WindowNull"]
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[id.getId]
  let mut hits : Array Name := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let s := n.toString
    if (has s "RicciFlow" || has s "Bamler") && frags.any (has s ·) &&
        !(has s "Uniform") then hits := hits.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  logInfo m!"{id.getId}: closure {seen.size}; banned-fragment hits: {hits.toList}"

open Lean Elab Command in
/-- List the project constants of the closure whose names contain a worldline fragment. -/
elab "#worldline_scan " id:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["AgeCompat", "ageCompat", "StaticChart", "staticChart",
    "WorldlineBackward", "worldlineBackward", "WorldlineComplete", "worldlineComplete",
    "ForwardReach", "forwardReach", "SameCharts", "sameCharts"]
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

#print axioms RicciFlow.Bamler.Structure.codimTwoConeRadialChartsNullAge_of_claim
#print axioms RicciFlow.Bamler.Structure.codimTwoConeRadialChartsNullAge_of_large
#print axioms RicciFlow.Bamler.Structure.codimTwoRegularSliceTdrrmNullAge_of_claim
#banned_scan RicciFlow.Bamler.Structure.codimTwoConeRadialChartsNullAge_of_claim
#banned_scan RicciFlow.Bamler.Structure.codimTwoConeRadialChartsNullAge_of_large
#banned_scan RicciFlow.Bamler.Structure.codimTwoRegularSliceTdrrmNullAge_of_claim
#worldline_scan RicciFlow.Bamler.Structure.codimTwoConeRadialChartsNullAge_of_claim
#worldline_scan RicciFlow.Bamler.Structure.codimTwoConeRadialChartsNullAge_of_large
#worldline_scan RicciFlow.Bamler.Structure.codimTwoRegularSliceTdrrmNullAge_of_claim
