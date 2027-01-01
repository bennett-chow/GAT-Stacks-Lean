import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowShiftRadialMassProof

/-! Audit (Lane C): the shift transport and shift radial mass children of
`CodimTwoTdrrmRowSplitLargeStatementGen`, closed over
`CodimTwoTdrrmRowShiftRadiusFloorStatementGen` and
`CodimTwoTdrrmRowShiftRadialLocalLowerStatementGen` (passed as hypotheses, not axioms). -/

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

#print axioms RicciFlow.Bamler.Structure.LimitRow.exists_wassersteinOne_drift_le
#print axioms RicciFlow.Bamler.Structure.LimitRow.wassersteinOne_segment_le
#print axioms RicciFlow.Bamler.Structure.codimTwoTdrrmRowShiftTransport_of_radiusFloor
#print axioms RicciFlow.Bamler.Structure.LimitRow.exists_ball_mass_ge
#print axioms RicciFlow.Bamler.Structure.CodimTwoBadRowGen.shift_radial_integrable
#print axioms RicciFlow.Bamler.Structure.codimTwoTdrrmRowShiftRadialMass_of_children

#banned_scan RicciFlow.Bamler.Structure.LimitRow.exists_wassersteinOne_drift_le
#banned_scan RicciFlow.Bamler.Structure.LimitRow.wassersteinOne_segment_le
#banned_scan RicciFlow.Bamler.Structure.codimTwoTdrrmRowShiftTransport_of_radiusFloor
#banned_scan RicciFlow.Bamler.Structure.LimitRow.exists_ball_mass_ge
#banned_scan RicciFlow.Bamler.Structure.CodimTwoBadRowGen.shift_radial_integrable
#banned_scan RicciFlow.Bamler.Structure.codimTwoTdrrmRowShiftRadialMass_of_children
