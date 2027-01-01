import RicciFlow.Bamler.Structure.CentredLimitWindowLinkRateProof
import RicciFlow.Checks.ClaudeC.WindowSurvivorClosedToyRefute001

/-! Audit (Lane C): (κ1b-2-ii) proved on route, (κ1b-2) over (κ1b-2-i) alone, and the toy check
of (A-closed) (`WindowSurvivorClosedToyRefute001.lean`). Axioms and banned-fragment closure scan
(fragments of `BallCaptureAudit004.lean`, as in `FlatProductComponentAudit010.lean`). -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.centredLimitWindowLinkRate
#print axioms RicciFlow.Bamler.Structure.centredLimitWindowLinkEarlyDrift_of_rateDecay
#print axioms RicciFlowToy.WindowSurvivorClosedCheck.invariant_Rb
#print axioms RicciFlowToy.WindowSurvivorClosedCheck.levelSurvival_Rb
#print axioms RicciFlowToy.WindowSurvivorClosedCheck.not_closed_survivors_Rb
#print axioms RicciFlowToy.WindowSurvivorClosedCheck.levelRegular_not_closed_Rb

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
    "StaticChart", "WorldlineBackward", "worldlineComplete",
    "Enlarged", "RadiusFloor", "WindowCurvatureBound", "CurvatureDecay"]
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

#banned_scan RicciFlow.Bamler.Structure.centredLimitWindowLinkRate
#banned_scan RicciFlow.Bamler.Structure.centredLimitWindowLinkEarlyDrift_of_rateDecay
