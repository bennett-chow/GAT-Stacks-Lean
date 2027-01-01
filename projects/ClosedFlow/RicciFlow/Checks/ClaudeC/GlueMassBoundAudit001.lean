import RicciFlow.Bamler.Structure.CodimTwoBadRowGlueMassBoundProof

/-! Audit (Lane C): axioms and banned-fragment constants in the closures of the glue mass bound
(`codimTwoBadRowGlueMassBound`), the glue mass (`codimTwoBadRowGlueMass`) and the regular slice
at an age over the whole-sequence input (`codimTwoRegularSliceAtAge_of_whole`). -/

set_option linter.style.longLine false

#print axioms RicciFlow.Analysis.Manifold.eventually_measure_image_le_of_local
#print axioms RicciFlow.Bamler.Structure.codimTwoBadRowGlueMassBoundLocal
#print axioms RicciFlow.Bamler.Structure.codimTwoBadRowGlueMassBound
#print axioms RicciFlow.Bamler.Structure.codimTwoBadRowGlueMass
#print axioms RicciFlow.Bamler.Structure.codimTwoRegularSliceAtAge_of_whole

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

#banned_scan RicciFlow.Bamler.Structure.codimTwoBadRowGlueMassBound
#banned_scan RicciFlow.Bamler.Structure.codimTwoBadRowGlueMass
#banned_scan RicciFlow.Bamler.Structure.codimTwoRegularSliceAtAge_of_whole
-- comparison: the allowed `limitRowRegularStar` closure
#banned_scan RicciFlow.Bamler.Structure.limitRowRegularStar
