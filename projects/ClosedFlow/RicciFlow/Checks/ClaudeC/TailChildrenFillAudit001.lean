import RicciFlow.Bamler.Structure.LimitRowConvergentPointFloorBridge
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceDensityMassProof

/-! Audit (Lane C): the tail children fills: PointFloor (clause 5) and its bad-row radius-floor
bridge, the glue potential (clause 1, along any `κ` and `κ = id`), the slice mass (clause 2) and
the mass statement over the clause-(3) bound child. Axioms and banned-fragment scan. -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.limitRowConvergentPointFloor
#print axioms RicciFlow.Bamler.Structure.codimTwoBadRowRegularLimitRadiusFloor
#print axioms RicciFlow.Bamler.Structure.limitRowGlueSliceKernel_tendsto
#print axioms RicciFlow.Bamler.Structure.codimTwoBadRowGluePotentialAlong
#print axioms RicciFlow.Bamler.Structure.codimTwoBadRowGluePotential
#print axioms RicciFlow.Bamler.Structure.badRowSliceDensity_rowSliceGlueLimitPotentialGen
#print axioms RicciFlow.Bamler.Structure.codimTwoBadRowSliceMassAlong_of_child
#print axioms RicciFlow.Bamler.Structure.codimTwoBadRowGlueMass_of_children
#print axioms RicciFlow.Bamler.Structure.codimTwoBadRowSliceDensityMass
#print axioms RicciFlow.Bamler.Structure.codimTwoBadRowSliceMassAlong
#print axioms RicciFlow.Bamler.Structure.codimTwoBadRowGlueMass_of_bound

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

#banned_scan RicciFlow.Bamler.Structure.limitRowConvergentPointFloor
#banned_scan RicciFlow.Bamler.Structure.codimTwoBadRowRegularLimitRadiusFloor
#banned_scan RicciFlow.Bamler.Structure.limitRowGlueSliceKernel_tendsto
#banned_scan RicciFlow.Bamler.Structure.codimTwoBadRowGluePotentialAlong
#banned_scan RicciFlow.Bamler.Structure.codimTwoBadRowGluePotential
#banned_scan RicciFlow.Bamler.Structure.badRowSliceDensity_rowSliceGlueLimitPotentialGen
#banned_scan RicciFlow.Bamler.Structure.codimTwoBadRowSliceMassAlong_of_child
#banned_scan RicciFlow.Bamler.Structure.codimTwoBadRowGlueMass_of_children
#banned_scan RicciFlow.Bamler.Structure.codimTwoBadRowSliceDensityMass
#banned_scan RicciFlow.Bamler.Structure.codimTwoBadRowSliceMassAlong
#banned_scan RicciFlow.Bamler.Structure.codimTwoBadRowGlueMass_of_bound
