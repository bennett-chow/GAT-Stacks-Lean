import RicciFlow.Bamler.Structure.CodimTwoBadRowRegularSliceNonemptyDenseConeData

/-! Audit (Lane C): `ℛ_{-a} ≠ ∅` from dense regular times and worldline completeness; cone data
over worldline completeness, without compact capture or singular-slice non-fullness. -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.limitRowSliceManifold_nonempty_of_regular
#print axioms RicciFlow.Bamler.Structure.codimTwoBadRowRegularSliceNonemptyStatic_of_worldline
#print axioms RicciFlow.Bamler.Structure.codimTwoRegularSliceTdrrmAtAge_of_alongStatic
#print axioms RicciFlow.Bamler.Structure.codimTwoRegularSliceConeDataAtAge_of_worldline
#print axioms RicciFlow.Bamler.Structure.codimTwoRegularSliceConeDataAtAge_of_worldlineLeaves

open Lean Elab Command in
/-- Scan the constant closure of a declaration for the given fragments; print the hits. -/
elab "#rsn_scan " id:ident frags:str* : command => do
  let env ← getEnv
  let bad : List String := (frags.map (·.getString)).toList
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
    let unif := has s "Unif" && !(has s "Uniform") && !(has s "UnifEigen") &&
      !(has s "UnifLoc")
    if bad.any (has s) || (bad.contains "Unif" && unif) then hits := hits.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  logInfo m!"{id.getId}: closure size {seen.size}; hits: {hits.toList}"

-- banned-list scan of the headline closures
#rsn_scan RicciFlow.Bamler.Structure.codimTwoBadRowRegularSliceNonemptyStatic_of_worldline "Box210NullEvery" "bamStruct_thm_2_5" "RadiusTransfer" "NashTransfer" "Cor_RRstar" "StarCover" "SubseqSmooth" "Thm214Nash" "NullEvery" "WindowNull" "AllDelta" "allDelta" "AllPhi" "allPhi" "Unif" "LimitRegularFlat" "SingularSliceNotFull" "CompactCapture" "sorry" "sorryAx"
#rsn_scan RicciFlow.Bamler.Structure.codimTwoRegularSliceConeDataAtAge_of_worldlineLeaves "Box210NullEvery" "bamStruct_thm_2_5" "RadiusTransfer" "NashTransfer" "Cor_RRstar" "StarCover" "SubseqSmooth" "Thm214Nash" "NullEvery" "WindowNull" "AllDelta" "allDelta" "AllPhi" "allPhi" "Unif" "LimitRegularFlat" "SingularSliceNotFull" "CompactCapture" "sorry" "sorryAx"

-- binder-level cycle check: the binder statements and the worldline reduction do not mention
-- the cone-limit / cone-data / slice-convergence-tail / same-charts statements
#rsn_scan RicciFlow.Bamler.Structure.CodimTwoRegularWorldlineCompleteStatementGen "ConeLimit" "ConeData" "SliceConvergenceTail" "SameCharts"
#rsn_scan RicciFlow.Bamler.Structure.Thm1560KernelWeakLeftStatement "ConeLimit" "ConeData" "SliceConvergenceTail" "SameCharts"
#rsn_scan RicciFlow.Bamler.Structure.CodimTwoWorldlineEndpointRadiusFloorStatementGen "ConeLimit" "ConeData" "SliceConvergenceTail" "SameCharts"
#rsn_scan RicciFlow.Bamler.Structure.codimTwoRegularWorldlineComplete_of_leaves' "ConeLimit" "ConeData" "SliceConvergenceTail" "SameCharts"
#rsn_scan RicciFlow.Bamler.Structure.codimTwoRegularPointStaticChart_of_leaves' "ConeLimit" "ConeData" "SliceConvergenceTail" "SameCharts"
#rsn_scan RicciFlow.Bamler.Structure.codimTwoBadRowRegularSliceNonemptyStatic_of_worldline "ConeLimit" "ConeData" "SliceConvergenceTail" "SameCharts"
#rsn_scan RicciFlow.Bamler.Structure.CodimTwoTdrrmRowEntropyFloorStatementGen "ConeLimit" "ConeData" "SliceConvergenceTail" "SameCharts"
#rsn_scan RicciFlow.Bamler.Structure.CodimTwoTdrrmRowStaticStatementGen "ConeLimit" "ConeData" "SliceConvergenceTail" "SameCharts"
#rsn_scan RicciFlow.Bamler.Structure.CodimTwoTdrrmRowSplitStatementGen "ConeLimit" "ConeData" "SliceConvergenceTail" "SameCharts"

-- provenance of the Nash/radius-transfer and star-cover hits: the two accepted inputs
#rsn_scan RicciFlow.Bamler.Structure.thm1560RegularTimesDense "NashTransfer" "RadiusTransfer" "StarCover" "NullAe" "NullEvery"
#rsn_scan RicciFlow.Bamler.Structure.limitRowRegularStar "NashTransfer" "RadiusTransfer" "StarCover" "NullAe" "NullEvery"
