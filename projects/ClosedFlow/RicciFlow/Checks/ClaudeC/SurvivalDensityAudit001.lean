import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowSurvivalDensityReduction

/-! Audit (Lane C): axioms and constant closure of
`limitRowRegularScaleWindowSurvivalDensity'_of_unscathed` (`L3-D` over `L3-DU`), scanned for the
banned, cycle and frontier name fragments (15.80 declaration rule). -/

#print axioms RicciFlow.Bamler.Structure.limitRowRegularScaleWindowSurvivalDensity'_of_unscathed

open Lean Elab Command in
/-- Scan the constant closure of a declaration for banned fragments; print the hits. -/
elab "#l3d_closure_scan " id:ident : command => do
  let env ← getEnv
  let bad : List String := ["Box210NullEvery", "NashTransfer", "Cor172", "1580", "Gen'_of",
    "RadiusTransfer", "Thm214Nash", "StarCover", "SubseqSmooth", "Thm1528NullEvery",
    "LimitRegularFlat", "LimitRowAlongCapture", "Subconverge", "Cor_RRstar", "sorry",
    "hBoot", "ConeSliceLimit", "FlatLimitScalar", "Prop171Other", "TwoSplitConeLink",
    "bamStruct_thm_2_5", "PointLimit", "VaryingAssembly", "FromVarying", "RowSlicePointKernel",
    "SurvivalStatement", "Survival'_of_density"]
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[id.getId]
  let mut hits : Array Name := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let s := n.toString
    let unif := has s "Unif" && !(has s "Uniform") && !(has s "UnifEigen") && !(has s "UnifLoc")
    if bad.any (has s) || unif then hits := hits.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  logInfo m!"{id.getId}: closure size {seen.size}; name hits: {hits.toList}"

#l3d_closure_scan
  RicciFlow.Bamler.Structure.limitRowRegularScaleWindowSurvivalDensity'_of_unscathed
