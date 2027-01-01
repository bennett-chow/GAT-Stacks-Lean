import RicciFlow.Bamler.Structure.CentredLimitCentreForwardSurvivalTransport

/-! Audit (Lane C): `CentredLimitCentreForwardSurvivalStatement` (frozen) over
`CentredLimitForwardDeathDensityStatement` (P1 child (ii), binder) and
`LimitRowSurvivorTransportStatement` (new, proved: `limitRowSurvivorTransport`); proved leaves
`CentredPastRows.limitRow_centre_kernel_floor` and `limitRowRegularDensityLowerPass`; the
adapters to P2 and to Lane A. Axioms and banned-fragment closure scan. -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.centredLimitCentreForwardSurvival_of_children
#print axioms RicciFlow.Bamler.Structure.centredLimitCentreForwardSurvival_of_deathDensity
#print axioms RicciFlow.Bamler.Structure.limitRowSurvivorTransport
#print axioms RicciFlow.Bamler.Structure.CentredPastRows.limitRow_centre_kernel_floor
#print axioms RicciFlow.Bamler.Structure.limitRowRegularDensityLowerPass
#print axioms RicciFlow.Bamler.Structure.mem_regularPart_of_restrict_Ioo
#print axioms RicciFlow.Bamler.Structure.centredLimitComponentForwardSurvival_of_centre
#print axioms RicciFlow.Bamler.Structure.centredLimitCentreForwardSurvival_centreWindow
#print axioms RicciFlow.Bamler.Structure.centredLimitCentreForwardSurvival_of_centreStatement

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


#banned_scan RicciFlow.Bamler.Structure.centredLimitCentreForwardSurvival_of_children
#banned_scan RicciFlow.Bamler.Structure.centredLimitCentreForwardSurvival_of_deathDensity
#banned_scan RicciFlow.Bamler.Structure.limitRowSurvivorTransport
#banned_scan RicciFlow.Bamler.Structure.limitRowRegularStar
#banned_scan RicciFlow.Bamler.Structure.limitRowWindowDensityPass
#banned_scan RicciFlow.Bamler.Structure.CentredPastRows.limitRow_centre_kernel_floor
#banned_scan RicciFlow.Bamler.Structure.limitRowRegularDensityLowerPass
#banned_scan RicciFlow.Bamler.Structure.mem_regularPart_of_restrict_Ioo
#banned_scan RicciFlow.Bamler.Structure.centredLimitComponentForwardSurvival_of_centre
#banned_scan RicciFlow.Bamler.Structure.centredLimitCentreForwardSurvival_centreWindow
