import RicciFlow.Bamler.Structure.CodimTwoConeDataGoodAgeCharts

/-! Audit (Lane C): the cone data at one good age and `hConeLimG` over it. Axioms, banned
fragments and worldline fragments (with `ForwardReach`) in the constant closures. -/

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
    "ForwardReach", "forwardReach"]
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

#print axioms RicciFlow.Bamler.Structure.codimTwoBadRowRegularSliceNonempty_goodAge
#print axioms RicciFlow.Bamler.Structure.codimTwoRegularSliceConeDataGoodAge_of_along
#print axioms RicciFlow.Bamler.Structure.codimTwoConeRadialChartsGen_of_goodAge
#print axioms RicciFlow.Bamler.Structure.codimTwoConeSliceLimitGen_of_goodAge
#print axioms RicciFlow.Bamler.Structure.codimTwoConeSliceLimitGen_of_sliceAlongGoodAge

#worldline_scan RicciFlow.Bamler.Structure.codimTwoBadRowRegularSliceNonempty_goodAge
#worldline_scan RicciFlow.Bamler.Structure.codimTwoRegularSliceConeDataGoodAge_of_along
#worldline_scan RicciFlow.Bamler.Structure.codimTwoConeRadialChartsGen_of_goodAge
#worldline_scan RicciFlow.Bamler.Structure.codimTwoConeSliceLimitGen_of_goodAge
#worldline_scan RicciFlow.Bamler.Structure.codimTwoConeSliceLimitGen_of_sliceAlongGoodAge

#banned_scan RicciFlow.Bamler.Structure.codimTwoBadRowRegularSliceNonempty_goodAge
#banned_scan RicciFlow.Bamler.Structure.codimTwoRegularSliceConeDataGoodAge_of_along
#banned_scan RicciFlow.Bamler.Structure.codimTwoConeRadialChartsGen_of_goodAge
#banned_scan RicciFlow.Bamler.Structure.codimTwoConeSliceLimitGen_of_sliceAlongGoodAge

open Lean Elab Command in
/-- Banned-fragment hits of the closure that are not in the closure of the allowed roots
`limitRowRegularStar`, `limitRowRegularStar_of_chartKernelNashLocalU`,
`thm1528StarCoverPoleOne` and `limitFromStrongSplitting`. -/
elab "#banned_residual " id:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["Box210NullEvery", "thm_2_5", "RadiusTransfer", "NashTransfer",
    "RRstar", "StarCover", "SubseqSmoothSubset", "Thm214Nash", "thm214Nash", "NullEvery",
    "Unif", "LimitRegularFlatGen", "limitRegularFlatGen", "LimitFromStrongSplitting",
    "limitFromStrongSplitting", "Thm1550", "thm1550", "WorkingAssumption", "workingAssumption",
    "EpsRegCodimTwo", "epsRegCodimTwo", "Prop161", "prop161", "WindowNull"]
  let closure (roots : Array Name) : NameSet := Id.run do
    let mut seen : NameSet := {}
    let mut stack := roots
    while h : stack.size > 0 do
      let n := stack.back
      stack := stack.pop
      if seen.contains n then continue
      seen := seen.insert n
      if let some ci := env.find? n then
        for c in ci.getUsedConstantsAsSet do
          unless seen.contains c do stack := stack.push c
    return seen
  let allowed := closure #[`RicciFlow.Bamler.Structure.limitRowRegularStar,
    `RicciFlow.Bamler.Structure.limitRowRegularStar_of_chartKernelNashLocalU,
    `RicciFlow.Bamler.Structure.thm1528StarCoverPoleOne,
    `RicciFlow.Bamler.Structure.limitFromStrongSplitting]
  let seen := closure #[id.getId]
  let mut hits : Array Name := #[]
  for n in seen.toList do
    let s := n.toString
    if (has s "RicciFlow" || has s "Bamler") && frags.any (has s ·) &&
        !(has s "Uniform") && !(allowed.contains n) then hits := hits.push n
  logInfo m!"{id.getId}: residual banned-fragment hits: {hits.toList}"

#banned_residual RicciFlow.Bamler.Structure.codimTwoBadRowRegularSliceNonempty_goodAge
#banned_residual RicciFlow.Bamler.Structure.codimTwoRegularSliceConeDataGoodAge_of_along
#banned_residual RicciFlow.Bamler.Structure.codimTwoConeSliceLimitGen_of_sliceAlongGoodAge
#banned_residual RicciFlow.Bamler.Structure.codimTwoRegularSliceTdrrmAtAge_of_alongStatic

#print axioms RicciFlow.Bamler.Structure.codimTwoConeSliceLimitGen_of_sliceLargeGoodAge
#worldline_scan RicciFlow.Bamler.Structure.codimTwoConeSliceLimitGen_of_sliceLargeGoodAge
#banned_residual RicciFlow.Bamler.Structure.codimTwoConeSliceLimitGen_of_sliceLargeGoodAge
