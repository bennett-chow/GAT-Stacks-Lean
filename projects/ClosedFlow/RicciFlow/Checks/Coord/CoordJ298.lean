import RicciFlow.Bamler.Structure.ConeALEBoxesSweep

/-! # J298 axiom and guard check: `ConeALEBoxesSweep` -/

open Lean Elab Command

/-- Scans the constants a declaration rests on (recursing through project constants only) and
reports any constant from a guarded module (`BoxesTwoSixteenEighteenSweep`,
`NashRowStarCoverGlue`, `BoxSweepOne`, `LimitRowSplittingCoordBoundProof`), the `hstar`-derived
core `nashTransferCore'_of_rowStarCover_sweep`, any `NashRowOriginalRadius*` constant, and the
constants used from `Box*Closure` modules. -/
def coordJ298GuardScan (root : Name) : CommandElabM Unit := do
  let env ← getEnv
  let badMods : Array Name := #[`RicciFlow.Bamler.Structure.BoxesTwoSixteenEighteenSweep,
    `RicciFlow.Bamler.Structure.NashRowStarCoverGlue, `RicciFlow.Bamler.Structure.BoxSweepOne,
    `RicciFlow.Bamler.Structure.LimitRowSplittingCoordBoundProof]
  let badConsts : Array Name :=
    #[`RicciFlow.Bamler.Structure.nashTransferCore'_of_rowStarCover_sweep]
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[root]
  let mut hits : Array Name := #[]
  let mut closureUses : Array Name := #[]
  let mut count : Nat := 0
  while 0 < stack.size do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let modName? := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
    let mut inProject := true
    if let some m := modName? then
      if badMods.contains m then hits := hits.push n
      let last := m.getString!
      if last.startsWith "Box" && last.endsWith "Closure" then closureUses := closureUses.push n
      inProject := (`RicciFlow).isPrefixOf m
    if badConsts.contains n then hits := hits.push n
    if (n.toString.splitOn "NashRowOriginalRadius").length > 1 then hits := hits.push n
    if !inProject then continue
    count := count + 1
    if let some ci := env.find? n then
      let used := ci.type.getUsedConstants ++ ((ci.value? true).map Expr.getUsedConstants).getD #[]
      for c in used do
        unless seen.contains c do stack := stack.push c
  logInfo m!"{root}: scanned {count} project constants; GUARD HITS: {hits}; \
    Box*Closure constants used: {closureUses}"

namespace RicciFlow.Bamler.Structure

#print axioms thm1569BackwardCutoffMass'_coneALE
#print axioms thm1569SelfsimilarConstant_coneALE
#print axioms centredForwardCoordinatesGen_coneALE
#print axioms bamStruct_add_2_7_coneALE
#print axioms bamStruct_thm_2_10_coneALE
#print axioms bamStruct_thm_2_11_coneALE
#print axioms bamStruct_thm_2_5_coneALE
#print axioms bamStruct_thm_2_4b_coneALE
#print axioms thm1569_four_coneALE
#print axioms bamStruct_thm_2_18_coneALE
#print axioms bamStruct_thm_2_18e_coneALE
#print axioms lem1527RegularStar_coneALE
#print axioms lem1527_four_coneALE
#print axioms bamStruct_thm_2_16'_coneALE

end RicciFlow.Bamler.Structure

run_cmd coordJ298GuardScan `RicciFlow.Bamler.Structure.bamStruct_thm_2_18_coneALE
run_cmd coordJ298GuardScan `RicciFlow.Bamler.Structure.bamStruct_thm_2_18e_coneALE
run_cmd coordJ298GuardScan `RicciFlow.Bamler.Structure.bamStruct_thm_2_16'_coneALE
run_cmd coordJ298GuardScan `RicciFlow.Bamler.Structure.lem1527RegularStar_coneALE
run_cmd coordJ298GuardScan `RicciFlow.Bamler.Structure.bamStruct_thm_2_4b_coneALE
