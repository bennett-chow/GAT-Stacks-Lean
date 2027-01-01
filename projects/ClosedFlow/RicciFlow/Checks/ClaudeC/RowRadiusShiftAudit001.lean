/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusShift
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusShiftChildren

/-! # Audit: the time-shift RowRadius sibling (interim, over the source-gap leaf C4) -/

set_option linter.style.longLine false

open RicciFlow.Bamler.Structure

#print axioms codimTwoTdrrmRowRadius_of_shift
#print axioms codimTwoTdrrmRowShiftSplit_of_children
#print axioms codimTwoTdrrmRowShiftEntropyFloor_of_transport
#check @codimTwoTdrrmRowRadius_of_shift
#check @codimTwoTdrrmRowShiftSplit_of_children
#check @codimTwoTdrrmRowShiftEntropyFloor_of_transport

/-! ## Banned-fragment scan of the constant closure -/

open Lean Elab Command in
/-- Print the constants in the closure of `n` whose names contain a banned fragment. -/
def rowRadiusShiftBannedScan (n : Name) : CommandElabM Unit := do
  let env ← getEnv
  let pats := ["Box210NullEvery", "bamStruct_thm_2_5", "RadiusTransfer", "NashTransfer",
    "Cor_RRstar_RR", "StarCover", "SubseqSmoothSubset", "Thm214Nash", "Thm1528NullEvery",
    "CodimTwoLimitRegularFlatGen", "limitRegularFlat", "regularPartCompactCapture_open",
    "AgeCompat", "StaticChart", "WorldlineBackward", "worldlineComplete", "Unif", "sorry"]
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[n]
  while h : todo.size > 0 do
    let c := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some ci := env.find? c then
      for d in ci.getUsedConstantsAsSet do
        unless seen.contains d do todo := todo.push d
  let hits := seen.toList.filter fun c =>
    pats.any fun p => (c.toString.splitOn p).length > 1
  logInfo m!"{n}: closure size {seen.size}; banned-fragment hits: {hits}"

run_cmd rowRadiusShiftBannedScan ``RicciFlow.Bamler.Structure.codimTwoTdrrmRowRadius_of_shift
run_cmd rowRadiusShiftBannedScan ``RicciFlow.Bamler.Structure.codimTwoTdrrmRowShiftSplit_of_children
run_cmd rowRadiusShiftBannedScan ``RicciFlow.Bamler.Structure.codimTwoTdrrmRowShiftEntropyFloor_of_transport
