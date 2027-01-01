import RicciFlow.Bamler.Structure.HLimGenFlatWindowLocalGeometry
import RicciFlow.Bamler.Structure.HLimGenPolePStarLinearBound

/-! Audit (Lane C): hLim general-`n` port rows 6 and 7 (`the project notes` §2).
Axioms and banned-fragment closure scan of the Gen local geometry and the Gen linear `P*`
bound, with their n=4 bridges. -/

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

#print axioms RicciFlow.Bamler.Structure.centredFlatWindowLocalGeometryGen
#print axioms RicciFlow.Bamler.Structure.centredFlatWindowLocalGeometryStatementGen_four
#print axioms RicciFlow.Bamler.Structure.centredFlatWindowLocalGeometry'_of_gen_four
#print axioms RicciFlow.Bamler.Structure.ClosedUnitRicciSource.abs_centredCoord_le_pstarLinearGen
#print axioms RicciFlow.Bamler.Structure.centredPolePStarLinearBound_coords
#print axioms RicciFlow.Bamler.Structure.centredPolePStarLinearBoundGen
#print axioms RicciFlow.Bamler.Structure.centredPolePStarLinearBoundStatementGen_four
#print axioms RicciFlow.Bamler.Structure.centredPolePStarLinearBound_of_gen_four

#banned_scan RicciFlow.Bamler.Structure.centredFlatWindowLocalGeometryGen
#banned_scan RicciFlow.Bamler.Structure.centredPolePStarLinearBoundGen
#banned_scan RicciFlow.Bamler.Structure.centredFlatWindowLocalGeometry'_of_gen_four
#banned_scan RicciFlow.Bamler.Structure.centredPolePStarLinearBound_of_gen_four
