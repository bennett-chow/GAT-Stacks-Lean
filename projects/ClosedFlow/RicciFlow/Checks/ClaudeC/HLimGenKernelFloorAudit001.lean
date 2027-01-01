import RicciFlow.Bamler.Structure.HLimGenKernelFloorProof

/-! Audit (Lane C): hLim general-`n` port, row 9 — the chart kernel floor, the pole mass and
the kernel Harnack bound in dimension `n` (`HLimGenKernelFloor.lean`, `HLimGenChartArea.lean`,
`HLimGenPoleMass.lean`, `HLimGenKernelHarnack.lean`, `HLimGenKernelFloorProof.lean`). Axioms and
banned-fragment closure scan. -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.centredChartKernelFloorGen
#print axioms RicciFlow.Bamler.Structure.centredChartKernelFloorGen_of_children
#print axioms RicciFlow.Bamler.Structure.centredChartPoleMassGen
#print axioms RicciFlow.Bamler.Structure.centredChartKernelHarnackGen
#print axioms RicciFlow.Bamler.Structure.kernel_chart_lower_of_rowGen
#print axioms RicciFlow.Bamler.Structure.setLIntegral_image_le_of_pullback_leGen
#print axioms RicciFlow.Bamler.Structure.lintegral_le_image_of_le_pullbackGen
#print axioms RicciFlow.Bamler.Structure.exists_poleMass_toleranceGen
#print axioms RicciFlow.Bamler.Structure.centredChartKernelFloor_of_gen_four
#print axioms RicciFlow.Bamler.Structure.centredChartPoleMass_of_gen_four
#print axioms RicciFlow.Bamler.Structure.centredChartKernelHarnack_of_gen_four
#print axioms RicciFlow.Bamler.Structure.centredChartKernelFloorStatementGen_four
#print axioms RicciFlow.Bamler.Structure.centredChartPoleMassStatementGen_four
#print axioms RicciFlow.Bamler.Structure.centredChartKernelHarnackStatementGen_four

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

#banned_scan RicciFlow.Bamler.Structure.centredChartKernelFloorGen
#banned_scan RicciFlow.Bamler.Structure.centredChartKernelFloorGen_of_children
#banned_scan RicciFlow.Bamler.Structure.centredChartPoleMassGen
#banned_scan RicciFlow.Bamler.Structure.centredChartKernelHarnackGen
#banned_scan RicciFlow.Bamler.Structure.kernel_chart_lower_of_rowGen
#banned_scan RicciFlow.Bamler.Structure.setLIntegral_image_le_of_pullback_leGen
#banned_scan RicciFlow.Bamler.Structure.lintegral_le_image_of_le_pullbackGen
#banned_scan RicciFlow.Bamler.Structure.exists_poleMass_toleranceGen
#banned_scan RicciFlow.Bamler.Structure.centredChartKernelFloor_of_gen_four
#banned_scan RicciFlow.Bamler.Structure.centredChartPoleMass_of_gen_four
#banned_scan RicciFlow.Bamler.Structure.centredChartKernelHarnack_of_gen_four
#banned_scan RicciFlow.Bamler.Structure.centredChartKernelFloorStatementGen_four
#banned_scan RicciFlow.Bamler.Structure.centredChartPoleMassStatementGen_four
#banned_scan RicciFlow.Bamler.Structure.centredChartKernelHarnackStatementGen_four
