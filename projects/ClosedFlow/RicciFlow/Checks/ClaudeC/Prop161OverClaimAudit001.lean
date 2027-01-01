import RicciFlow.Bamler.Structure.Prop161OverClaim

/-! Audit (Lane C): Prop 16.1 (`EpsRegCodimTwoDomainStatement`) and `hConeLimG` over the Claim
alone; axioms and the banned-fragment constants of the closures. -/

set_option linter.style.longLine false

open Lean Elab Command in
/-- List the project constants of the closure whose names contain a banned fragment. -/
elab "#banned_scan " id:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["Box210NullEvery", "thm_2_5", "RadiusTransfer", "NashTransfer",
    "RRstar", "StarCover", "SubseqSmoothSubset", "Thm214Nash", "thm214Nash", "NullEvery",
    "Unif", "LimitRegularFlatGen", "limitRegularFlatGen", "LimitFromStrongSplitting",
    "limitFromStrongSplitting", "WorkingAssumption", "workingAssumption", "RowSplitLarge",
    "StaticRadiusTransfer", "ForwardReach", "SameCharts", "AgeCompat", "StaticChart",
    "WorldlineBackward", "WorldlineComplete"]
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

#print axioms RicciFlow.Bamler.Structure.epsRegCodimTwoDomain_of_claim
#print axioms RicciFlow.Bamler.Structure.codimTwoConeSliceLimitGen_of_claim
#banned_scan RicciFlow.Bamler.Structure.epsRegCodimTwoDomain_of_claim
#banned_scan RicciFlow.Bamler.Structure.limitRowRegularStar
