import RicciFlow.Bamler.Structure.Prop161Proved

/-! Audit (Lane C, add-only after the independent audit of 69aaab2020): widened banned scan of
Prop 16.1 and `hConeLimG`, with no `Uniform` exclusion. -/

set_option linter.style.longLine false

open Lean Elab Command in
/-- List the project constants of the closure whose names contain a banned fragment. -/
elab "#banned_scan2 " id:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["Box210", "box210", "thm_2_5", "RadiusTransfer", "NashTransfer",
    "RRstar", "StarCover", "SubseqSmoothSubset", "Thm214Nash", "thm214Nash", "NullEvery",
    "Unif", "unif", "LimitRegularFlatGen", "limitRegularFlatGen", "LimitFromStrongSplitting",
    "limitFromStrongSplitting", "WorkingAssumption", "workingAssumption", "RowSplitLarge",
    "StaticRadiusTransfer", "ForwardReach", "SameCharts", "AgeCompat", "StaticChart",
    "WorldlineBackward", "WorldlineComplete", "Cor172", "cor172", "Prop171", "prop171",
    "Prop173", "prop173", "CodimFour", "codimFour", "codim4", "Codim4", "NullSliceAE",
    "nullSliceAE", "WorkingAssumptionThree", "workingAssumptionThree"]
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[id.getId]
  let mut hits : Array Name := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let s := n.toString
    if (has s "RicciFlow" || has s "Bamler") && frags.any (has s ·) then hits := hits.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  logInfo m!"{id.getId}: closure {seen.size}; banned-fragment hits ({hits.size}): {hits.toList}"

#print axioms RicciFlow.Bamler.Structure.codimTwoConeSliceLimitGen
#print axioms RicciFlow.Bamler.Structure.epsRegCodimTwoDomain
#banned_scan2 RicciFlow.Bamler.Structure.epsRegCodimTwoDomain
#banned_scan2 RicciFlow.Bamler.Structure.codimTwoConeSliceLimitGen
#banned_scan2 RicciFlow.Bamler.Structure.limitRowRegularStar
