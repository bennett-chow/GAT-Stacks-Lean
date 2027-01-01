import RicciFlow.Bamler.Structure.HLimGenWindowHamilton

/-! Audit (Lane C): hLim general-`n` port, row 3 — Shi's estimates on the fixed forward window
in dimension `n` (`HLimGenWindowShiStep.lean`, `HLimGenWindowHamilton.lean`), and row 5 over
the initial-geometry binder. Axioms and banned-fragment closure scan, plus the SameCharts
fragments (AgeCompat, StaticChart, WorldlineBackward). -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.forwardWindowCurvDerivBoundGen_of_initialGeometry
#print axioms RicciFlow.Bamler.Structure.forwardWindowHamiltonGen
#print axioms RicciFlow.Bamler.Structure.forwardWindowShiGen_of_hamilton
#print axioms RicciFlow.Bamler.Structure.forwardWindowShiGen_of_initialGeometry
#print axioms RicciFlow.Bamler.Structure.forwardWindowShiGen_four
#print axioms RicciFlow.Bamler.Structure.forwardFlatChartsGen_of_initialGeometry

open Lean Elab Command in
/-- List the project constants of the closure whose names contain a banned fragment. -/
elab "#banned_scan " id:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["Box210NullEvery", "thm_2_5", "RadiusTransfer", "NashTransfer",
    "RRstar", "StarCover", "SubseqSmoothSubset", "Thm214Nash", "thm214Nash", "NullEvery",
    "Unif", "LimitRegularFlatGen", "limitRegularFlatGen", "LimitFromStrongSplitting",
    "limitFromStrongSplitting", "Thm1550", "thm1550", "WorkingAssumption", "workingAssumption",
    "EpsRegCodimTwo", "epsRegCodimTwo", "Prop161", "prop161", "WindowNull", "AgeCompat",
    "StaticChart", "WorldlineBackward", "worldlineComplete"]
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

#banned_scan RicciFlow.Bamler.Structure.forwardWindowCurvDerivBoundGen_of_initialGeometry
#banned_scan RicciFlow.Bamler.Structure.forwardWindowHamiltonGen
#banned_scan RicciFlow.Bamler.Structure.forwardWindowShiGen_of_hamilton
#banned_scan RicciFlow.Bamler.Structure.forwardWindowShiGen_of_initialGeometry
#banned_scan RicciFlow.Bamler.Structure.forwardWindowShiGen_four
#banned_scan RicciFlow.Bamler.Structure.forwardFlatChartsGen_of_initialGeometry
