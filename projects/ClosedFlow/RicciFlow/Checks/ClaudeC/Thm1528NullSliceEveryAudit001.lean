import RicciFlow.Bamler.Structure.Thm1528NullSliceEveryProof

/-! Audit (Lane C): axioms and constant closure of Theorem 15.28(b) at every time, `Δ ≥ 3`
(`thm1528NullSliceEvery`), scanned for the banned fragments (elab from
`AlongBannedScanAudit001.lean`, plus `Thm1528Cover`, `NullEveryOfCover`, `SameCharts`
fragments). -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.thm1528NullSliceEvery
#print axioms RicciFlow.Bamler.Structure.thm1528NullSliceEvery_piece
#print axioms RicciFlow.Bamler.Structure.CanonicalSplittingRegularity.mono_delta_sliceEvery

open Lean Elab Command in
/-- List the project constants of the closure whose names contain a banned fragment. -/
elab "#banned_scan " id:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["Box210NullEvery", "thm_2_5", "RadiusTransfer", "NashTransfer",
    "RRstar", "StarCover", "SubseqSmoothSubset", "Thm214Nash", "thm214Nash", "NullEvery",
    "Unif", "LimitRegularFlatGen", "limitRegularFlatGen", "LimitFromStrongSplitting",
    "limitFromStrongSplitting", "Thm1550", "thm1550", "WorkingAssumption", "workingAssumption",
    "EpsRegCodimTwo", "epsRegCodimTwo", "Prop161", "prop161", "WindowNull", "Thm1528Cover",
    "thm1528Cover", "AgeCompat", "StaticChart", "WorldlineBackward", "worldlineComplete",
    "regularPartCompactCapture_open", "codimTwoTdrrmRowStatic", "sorry"]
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

#banned_scan RicciFlow.Bamler.Structure.thm1528NullSliceEvery
#banned_scan RicciFlow.Bamler.Structure.thm1528NullSliceEvery_piece
#banned_scan RicciFlow.Bamler.Structure.CanonicalSplittingRegularity.mono_delta_sliceEvery
