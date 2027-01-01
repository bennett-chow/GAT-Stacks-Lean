import RicciFlow.Bamler.Structure.Thm1569HcutClosedAndNashFloor

/-! # J673 axiom and guard check: `Thm1569HcutClosedAndNashFloor` -/

open Lean Elab Command

/-- Scans the constants a declaration rests on (recursing through project constants only) and
reports every constant whose name contains a guarded fragment or lies in a guarded module. -/
def coordJ673GuardScan (root : Name) : CommandElabM Unit := do
  let env ← getEnv
  let badMods : Array String := #["Box216BridgeTransport", "BoxesTwoSixteenEighteenSweep",
    "NashRowStarCoverGlue", "BoxSweepOne", "LimitRowSplittingCoordBoundProof"]
  let badFrags : Array String := #["StarCover", "starCover", "NashRowOriginalRadius",
    "nashRowOriginalRadius", "pointedNashBasicProperties_on_interval", "Thm1569Tensor",
    "hessTensorAt", "SlabRadiusUnscathedStatement", "NashTransferSmallScale",
    "nashTransferSmallScale"]
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[root]
  let mut hits : Array Name := #[]
  let mut count : Nat := 0
  while 0 < stack.size do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let modName? := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
    let mut inProject := true
    if let some m := modName? then
      if badMods.contains m.getString! then hits := hits.push n
      inProject := (`RicciFlow).isPrefixOf m
    for f in badFrags do
      if (n.toString.splitOn f).length > 1 then hits := hits.push n
    if !inProject then continue
    count := count + 1
    if let some ci := env.find? n then
      let used := ci.type.getUsedConstants ++ ((ci.value? true).map Expr.getUsedConstants).getD #[]
      for c in used do
        unless seen.contains c do stack := stack.push c
  logInfo m!"{root}: scanned {count} project constants; GUARD HITS: {hits}"

namespace RicciFlow.Bamler.Structure

#print axioms thm1569SlabRadiusBackwardChart'
#print axioms thm1569SlabRadiusChartRicci'
#print axioms thm1569SlabRadiusChartBound'
#print axioms thm1569SlabRadiusBackwardExistence'
#print axioms thm1569SlabRadiusFlowLineEntry'
#print axioms thm1569LimitCutoff'_four
#print axioms thm1569LimitCutoff'_euclidean
#print axioms thm1569SlabRadiusNashFloor'
#print axioms thm1569EndpointLimit'_of_forwardExistence

end RicciFlow.Bamler.Structure

run_cmd coordJ673GuardScan `RicciFlow.Bamler.Structure.thm1569LimitCutoff'_euclidean
run_cmd coordJ673GuardScan `RicciFlow.Bamler.Structure.thm1569SlabRadiusNashFloor'
