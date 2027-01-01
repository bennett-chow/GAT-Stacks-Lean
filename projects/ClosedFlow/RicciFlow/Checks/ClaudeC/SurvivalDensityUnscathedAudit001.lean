import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowSurvivalDensityUnscathedAssembly

/-! Audit (Lane C): axioms and constant closure of `L3-DU`
(`LimitRowRegularScaleWindowSurvivalDensityUnscathedStatement'`) over its children, of the two
proved children `DU-K` and `DU-V`, and of the assembly over the three stage children, scanned for
the banned, cycle and frontier name fragments (15.80 declaration rule). -/

open RicciFlow.Bamler.Structure

#print axioms limitRowRegularScaleWindowSurvivalDensityUnscathed'_of_children
#print axioms limitRowStaticWorldlineKernelLower
#print axioms limitRowWindowDensityPass
#print axioms limitRowRegularScaleWindowSurvivalDensityUnscathed'_of_stageChildren

open Lean Elab Command in
/-- Scan the constant closure of a declaration for banned fragments; print the hits. -/
elab "#l3du_closure_scan " id:ident : command => do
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

#l3du_closure_scan
  RicciFlow.Bamler.Structure.limitRowRegularScaleWindowSurvivalDensityUnscathed'_of_children

#l3du_closure_scan
  RicciFlow.Bamler.Structure.limitRowStaticWorldlineKernelLower

#l3du_closure_scan
  RicciFlow.Bamler.Structure.limitRowWindowDensityPass

#l3du_closure_scan
  RicciFlow.Bamler.Structure.limitRowRegularScaleWindowSurvivalDensityUnscathed'_of_stageChildren
