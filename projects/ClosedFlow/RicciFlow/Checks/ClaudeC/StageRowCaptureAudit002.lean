import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowStageRowCaptureRows

/-! Audit (Lane C): the rows child of `L4a′-S⁺` discharged by `selbr_window_rows_thm924`. -/

#print axioms RicciFlow.Bamler.Structure.limitRowWindowRowsThm924'
#print axioms RicciFlow.Bamler.Structure.limitRowRegularScaleWindowStageRowCaptureNbhd'_of_two

open Lean Elab Command in
/-- Scan the constant closure of a declaration for banned fragments; print the hits. -/
elab "#s2_closure_scan " id:ident : command => do
  let env ← getEnv
  let bad : List String := ["Box210NullEvery", "NashTransfer", "Cor172", "1580", "Gen'_of",
    "RadiusTransfer", "Thm214Nash", "StarCover", "SubseqSmooth", "Thm1528NullEvery",
    "LimitRegularFlat", "LimitRowAlongCapture", "Subconverge", "Cor_RRstar", "sorry",
    "hBoot", "ConeSliceLimit", "FlatLimitScalar", "Prop171Other", "TwoSplitConeLink"]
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
    let unif := has s "Unif" && !(has s "Uniform") && !(has s "UnifEigen") && !(has s "UnifLoc")
    if bad.any (has s) || unif then hits := hits.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  logInfo m!"{id.getId}: closure size {seen.size}; name hits: {hits.toList}"

#s2_closure_scan RicciFlow.Bamler.Structure.limitRowWindowRowsThm924'
#s2_closure_scan RicciFlow.Bamler.Structure.limitRowRegularScaleWindowStageRowCaptureNbhd'_of_two
