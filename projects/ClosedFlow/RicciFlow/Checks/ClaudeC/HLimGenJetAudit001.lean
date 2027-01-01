import RicciFlow.Bamler.Structure.HLimGenJetComparison

/-! Audit (Lane C): hLim general-`n` port, row 10 — the chart jet comparison
(`HLimGenJetPointwise.lean`, `HLimGenJetComparison.lean`). Axioms and banned-fragment
closure scan, plus the SameCharts fragments. -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.chartJetComparisonGen_pointwise
#print axioms RicciFlow.Bamler.Structure.chartJetComparison_pointwise_of_gen_four
#print axioms RicciFlow.Bamler.Structure.eventually_flat_jet_boundsGen
#print axioms RicciFlow.Bamler.Structure.centredChartJetComparisonConstGen'
#print axioms RicciFlow.Bamler.Structure.centredChartJetComparisonGen'
#print axioms RicciFlow.Bamler.Structure.centredChartJetComparisonStatementGen'_four
#print axioms RicciFlow.Bamler.Structure.centredChartJetComparison'_of_gen_four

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

#banned_scan RicciFlow.Bamler.Structure.chartJetComparisonGen_pointwise
#banned_scan RicciFlow.Bamler.Structure.chartJetComparison_pointwise_of_gen_four
#banned_scan RicciFlow.Bamler.Structure.eventually_flat_jet_boundsGen
#banned_scan RicciFlow.Bamler.Structure.centredChartJetComparisonConstGen'
#banned_scan RicciFlow.Bamler.Structure.centredChartJetComparisonGen'
#banned_scan RicciFlow.Bamler.Structure.centredChartJetComparisonStatementGen'_four
#banned_scan RicciFlow.Bamler.Structure.centredChartJetComparison'_of_gen_four

open Lean Elab Command in
/-- List the project constants of the closure whose names contain a SameCharts fragment. -/
elab "#samecharts_scan " id:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["AgeCompat", "ageCompat", "StaticChart", "staticChart",
    "codimTwoRegularPointStaticChart_of_worldlineComplete", "WorldlineBackward",
    "worldlineBackward"]
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[id.getId]
  let mut hits : Array Name := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let s := n.toString
    if frags.any (has s ·) then hits := hits.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  logInfo m!"{id.getId}: closure {seen.size}; SameCharts-fragment hits: {hits.toList}"

#samecharts_scan RicciFlow.Bamler.Structure.centredChartJetComparisonGen'
#samecharts_scan RicciFlow.Bamler.Structure.centredChartJetComparison'_of_gen_four
