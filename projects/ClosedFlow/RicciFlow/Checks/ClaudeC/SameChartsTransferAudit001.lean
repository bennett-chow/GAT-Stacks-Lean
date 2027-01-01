import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsTransferProof

/-! Audit (Lane C): the unprimed coordinate and radial same-chart transfers over the capture,
time transport and slice-limit children; axioms and banned-fragment closure scan. -/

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

#print axioms RicciFlow.Bamler.Structure.mapCInfConvergenceOnCompacts_precomp_varying
#print axioms RicciFlow.Bamler.Structure.sameChartsTransfer_local
#print axioms RicciFlow.Bamler.Structure.sameChartsTransfer_whole
#print axioms RicciFlow.Bamler.Structure.codimTwoConeSameChartsCoordTransfer_of_capture
#print axioms RicciFlow.Bamler.Structure.codimTwoConeSameChartsRadialTransfer_of_capture

#banned_scan RicciFlow.Bamler.Structure.mapCInfConvergenceOnCompacts_precomp_varying
#banned_scan RicciFlow.Bamler.Structure.sameChartsTransfer_local
#banned_scan RicciFlow.Bamler.Structure.sameChartsTransfer_whole
#banned_scan RicciFlow.Bamler.Structure.codimTwoConeSameChartsCoordTransfer_of_capture
#banned_scan RicciFlow.Bamler.Structure.codimTwoConeSameChartsRadialTransfer_of_capture
