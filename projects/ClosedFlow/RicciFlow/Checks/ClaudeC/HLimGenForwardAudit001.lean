import RicciFlow.Bamler.Structure.HLimGenForwardFlatCharts

/-! Audit (Lane C): hLim general-`n` port rows 4 and 5. Axioms of the headline theorems and
banned-fragment constants in their closures. -/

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
    "EpsRegCodimTwo", "epsRegCodimTwo", "Prop161", "prop161", "WindowNull",
    "AgeCompat", "StaticChart", "WorldlineBackward", "worldlineComplete"]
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

#print axioms RicciFlow.Bamler.Structure.forwardWindowCompactnessGen
#print axioms RicciFlow.Bamler.Structure.forwardWindowCompactness_of_gen
#print axioms RicciFlow.Bamler.Structure.forwardFlatChartsGen_of_children
#print axioms RicciFlow.Bamler.Structure.forwardFlatChartsGen_four_of_shi
#print axioms RicciFlow.Bamler.Structure.forwardFlatChartsStatementGen_four
#print axioms RicciFlow.Bamler.Structure.forwardWindowShiStatementGen_four
#print axioms RicciFlow.Bamler.Structure.chartsInitialGeometryGen_four

#banned_scan RicciFlow.Bamler.Structure.forwardWindowCompactnessGen
#banned_scan RicciFlow.Bamler.Structure.forwardFlatChartsGen_of_children
#banned_scan RicciFlow.Bamler.Structure.forwardFlatChartsGen_four_of_shi
