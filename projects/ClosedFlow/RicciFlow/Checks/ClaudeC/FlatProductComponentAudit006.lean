import RicciFlow.Bamler.Structure.CentredLimitWindowCoordinateProof

/-! Audit (Lane C): child 7b-1(α1) `CentredLimitWindowCoordinateStatement`, proved in
`CentredLimitWindowCoordinateProof.lean`. Axioms and banned-fragment closure scan, with the
regress fragments `Enlarged`, `RadiusFloor`, `WindowCurvatureBound`, `CurvatureDecay`. -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.centredLimitWindowCoordinate
#print axioms RicciFlow.Bamler.Structure.centredLimitWindowCoordinate_chart

open Lean Elab Command in
/-- List the project constants of the closure whose names contain a banned fragment. -/
elab "#banned_scan " id:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["Box210NullEvery", "thm_2_5", "RadiusTransfer", "NashTransfer",
    "RRstar", "StarCover", "SubseqSmoothSubset", "Thm214Nash", "thm214Nash", "NullEvery",
    "Unif", "LimitRegularFlatGen", "limitRegularFlatGen", "LimitFromStrongSplitting",
    "limitFromStrongSplitting", "Thm1550", "thm1550", "WorkingAssumption", "workingAssumption",
    "EpsRegCodimTwo", "epsRegCodimTwo", "Prop161", "prop161", "WindowNull", "AgeCompat",
    "StaticChart", "WorldlineBackward", "worldlineComplete",
    "Enlarged", "RadiusFloor", "WindowCurvatureBound", "CurvatureDecay"]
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

#banned_scan RicciFlow.Bamler.Structure.centredLimitWindowCoordinate
#banned_scan RicciFlow.Bamler.Structure.centredLimitWindowCoordinate_chart

open Lean Elab Command in
/-- Print one dependency path from `root` to `target` in the constant closure (BFS). -/
elab "#closure_path " root:ident target:ident : command => do
  let env ← getEnv
  let mut parent : NameMap Name := {}
  let mut seen : NameSet := ({} : NameSet).insert root.getId
  let mut queue : Array Name := #[root.getId]
  let mut idx := 0
  let mut found := false
  while idx < queue.size && !found do
    let n := queue[idx]!
    idx := idx + 1
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do
          seen := seen.insert c
          parent := parent.insert c n
          queue := queue.push c
          if c == target.getId then found := true
  let mut path : List Name := []
  if found then
    let mut cur := target.getId
    path := [cur]
    while cur != root.getId do
      cur := (parent.get? cur).getD root.getId
      path := cur :: path
  logInfo m!"path {root.getId} → {target.getId}: {path}"

#banned_scan RicciFlow.Bamler.Structure.centredBaseKernelFloor
#banned_scan RicciFlow.Bamler.Structure.limitFromStrongSplitting
#banned_scan RicciFlow.Bamler.Structure.centredLimitPastSplitting'_of_kernelFloor
#closure_path RicciFlow.Bamler.Structure.centredLimitWindowCoordinate RicciFlow.Bamler.Structure.limitRowWindowRadiusTransferAt_of_nashTransfer
#closure_path RicciFlow.Bamler.Structure.centredLimitWindowCoordinate RicciFlow.Bamler.Structure.limitRowGlueRadiusFloorClosed
#closure_path RicciFlow.Bamler.Structure.centredLimitWindowCoordinate RicciFlow.Bamler.Structure.limitRowWindowNullAeAt_of_cover
#closure_path RicciFlow.Bamler.Structure.centredLimitWindowCoordinate RicciFlow.Bamler.Structure.thm1528StarCoverPole
#closure_path RicciFlow.Bamler.Structure.centredLimitWindowCoordinate RicciFlow.Bamler.Structure.NashTransferEntropyConvergenceStatement'
#closure_path RicciFlow.Bamler.Structure.centredLimitWindowCoordinate RicciFlow.Bamler.Structure.limitRowRegularStar
