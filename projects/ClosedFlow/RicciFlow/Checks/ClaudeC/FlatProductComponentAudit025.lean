import RicciFlow.Bamler.Structure.CentredLimitWindowLinkCoordSupScaleProof

/-! Audit (Lane C): (κ1b-1b′) at the curvature scale. The `P*` transport child
(`closedUnitRicciSourcePStarScaleTransport`), the sibling (b′) (`centredLimitWindowLinkCoordSup'`),
the parent variant (`centredLimitWindowLinkTimeLipschitz_of_coordSup'`) and the closed (κ1b-1)
(`centredLimitWindowLinkTimeLipschitz`). Axioms and banned-fragment closure scan. -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.closedUnitRicciSourcePStarScaleTransport
#print axioms RicciFlow.Bamler.Structure.centredLimitWindowLinkCoordSup'
#print axioms RicciFlow.Bamler.Structure.centredLimitWindowLinkTimeLipschitz_of_coordSup'
#print axioms RicciFlow.Bamler.Structure.centredLimitWindowLinkTimeLipschitz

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

#banned_scan RicciFlow.Bamler.Structure.closedUnitRicciSourcePStarScaleTransport
#banned_scan RicciFlow.Bamler.Structure.centredLimitWindowLinkCoordSup'
#banned_scan RicciFlow.Bamler.Structure.centredLimitWindowLinkTimeLipschitz_of_coordSup'
#banned_scan RicciFlow.Bamler.Structure.centredLimitWindowLinkTimeLipschitz
#banned_scan RicciFlow.Bamler.Structure.limitRowWorldlineForwardTransport
