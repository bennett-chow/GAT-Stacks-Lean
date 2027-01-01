import RicciFlow.Bamler.Structure.CentredLimitForwardSurvivalDistChildren
import RicciFlow.Bamler.Structure.CentredLimitComponentForwardSurvival

/-! Audit (Lane C): P1 `CentredLimitForwardSurvivalDistStatement` (weakening of the general
7a-5b, centre corollary, closure over the density-floor and death-density children) and P2
`CentredLimitComponentForwardSurvivalStatement` (closure over 7a-4, the P1 centre corollary and
the open-closed child; connectedness step and glue proved). Axioms and banned-fragment closure
scan, with the regress fragments. -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.centredLimitForwardSurvivalDist_of_general
#print axioms RicciFlow.Bamler.Structure.centredLimitForwardSurvival_centre
#print axioms RicciFlow.Bamler.Structure.centredLimitForwardSurvivalDist_of_children
#print axioms RicciFlow.Bamler.Structure.isPreconnected_prop_of_locally_iff
#print axioms RicciFlow.Bamler.Structure.halfRadiusChart_of_heights_of_survival
#print axioms RicciFlow.Bamler.Structure.centredLimitHalfForwardSurvives_centre
#print axioms RicciFlow.Bamler.Structure.centredLimitComponentForwardSurvival_of_children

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


#banned_scan RicciFlow.Bamler.Structure.centredLimitForwardSurvivalDist_of_general
#banned_scan RicciFlow.Bamler.Structure.centredLimitForwardSurvival_centre
#banned_scan RicciFlow.Bamler.Structure.centredLimitForwardSurvivalDist_of_children
#banned_scan RicciFlow.Bamler.Structure.isPreconnected_prop_of_locally_iff
#banned_scan RicciFlow.Bamler.Structure.halfRadiusChart_of_heights_of_survival
#banned_scan RicciFlow.Bamler.Structure.centredLimitHalfForwardSurvives_centre
#banned_scan RicciFlow.Bamler.Structure.centredLimitComponentForwardSurvival_of_children
