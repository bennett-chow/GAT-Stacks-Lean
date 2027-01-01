import RicciFlow.Bamler.Structure.CodimTwoConeLinkVolumeAtAgeProof
import RicciFlow.Bamler.Structure.CodimTwoConeTightnessNullAgeProof
import RicciFlow.Bamler.Structure.CodimTwoConeAgeChartsCompressionProof

/-! Audit (Lane C): axioms and constant scans of three children of the single-age parent
`codimTwoConeSliceLimitGen_of_singleAge`, and of the parent over the remaining binders. -/

set_option linter.style.longLine false

namespace RicciFlow.Bamler.Structure.SingleAgeChildrenAudit001

open RicciFlow.Bamler.Structure

/-- Audit only: the single-age parent with the three proved children plugged in. -/
theorem singleAgeParent_of_radial_slice {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (hRad : CodimTwoConeRadialChartsNullAgeStatementGen.{0} E n)
    (hSlice : CodimTwoBadRowSliceConvergenceTailStatement.{0} E n) :
    CodimTwoConeSliceLimitStatementGen.{0} E n :=
  codimTwoConeSliceLimitGen_of_singleAge hRad (codimTwoConeAgeChartsCompressionGen n)
    (codimTwoConeTightnessNullAge_of_slice hSlice) (codimTwoConeLinkVolumeAtAgeGen n)

end RicciFlow.Bamler.Structure.SingleAgeChildrenAudit001

#print axioms RicciFlow.Bamler.Structure.codimTwoConeLinkVolumeAtAgeGen
#print axioms RicciFlow.Bamler.Structure.codimTwoConeTightnessNullAge_of_regularSlice
#print axioms RicciFlow.Bamler.Structure.codimTwoConeTightnessNullAge_of_slice
#print axioms RicciFlow.Bamler.Structure.codimTwoConeAgeChartsCompressionGen
#print axioms RicciFlow.Bamler.Structure.SingleAgeChildrenAudit001.singleAgeParent_of_radial_slice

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

#banned_scan RicciFlow.Bamler.Structure.codimTwoConeLinkVolumeAtAgeGen
#banned_scan RicciFlow.Bamler.Structure.codimTwoConeTightnessNullAge_of_slice
#banned_scan RicciFlow.Bamler.Structure.codimTwoConeAgeChartsCompressionGen
#banned_scan RicciFlow.Bamler.Structure.SingleAgeChildrenAudit001.singleAgeParent_of_radial_slice
#worldline_scan RicciFlow.Bamler.Structure.codimTwoConeLinkVolumeAtAgeGen
#worldline_scan RicciFlow.Bamler.Structure.codimTwoConeTightnessNullAge_of_slice
#worldline_scan RicciFlow.Bamler.Structure.codimTwoConeAgeChartsCompressionGen
#worldline_scan RicciFlow.Bamler.Structure.SingleAgeChildrenAudit001.singleAgeParent_of_radial_slice

open Lean Elab Command in
/-- Print one dependency path from the first constant to the second. -/
elab "#dep_path " src:ident tgt:ident : command => do
  let env ← getEnv
  let mut parent : NameMap Name := {}
  let mut seen : NameSet := ({} : NameSet).insert src.getId
  let mut queue : Array Name := #[src.getId]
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
          if c == tgt.getId then found := true
  let mut path : List Name := []
  let mut cur := tgt.getId
  if found then
    path := [cur]
    while cur != src.getId do
      cur := (parent.find? cur).getD src.getId
      path := cur :: path
  logInfo m!"path {src.getId} → {tgt.getId}: {path}"

#dep_path RicciFlow.Bamler.Structure.codimTwoConeTightnessNullAge_of_slice RicciFlow.Bamler.Structure.NashTransferEntropyConvergenceStatement'
#dep_path RicciFlow.Bamler.Structure.codimTwoConeTightnessNullAge_of_slice RicciFlow.Bamler.Structure.thm1528StarCoverPole
#dep_path RicciFlow.Bamler.Structure.codimTwoConeTightnessNullAge_of_slice RicciFlow.Bamler.Structure.limitRowWindowNullAeAt_of_cover
#dep_path RicciFlow.Bamler.Structure.codimTwoConeTightnessNullAge_of_slice RicciFlow.Bamler.Structure.LimitRowWindowNullAeAtStatement
