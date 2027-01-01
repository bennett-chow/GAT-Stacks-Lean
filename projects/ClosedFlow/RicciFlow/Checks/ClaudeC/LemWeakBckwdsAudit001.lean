import RicciFlow.Bamler.Structure.LemWeakBckwdsPseudoThreaded

/-! Audit (Lane C): `Lem_weak_bckwds_pseudo` threaded at `Δ = 2`, and `hLim` over the
FlatCore leaves and the threaded flat-development child. Axioms and a banned-fragment
constant-closure scan (elaborator from `AlongBannedScanAudit001.lean`). -/

set_option linter.style.longLine false

open Lean Elab Command in
/-- List the project constants of the closure whose names contain a banned fragment. -/
elab "#banned_scan " id:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["Box210NullEvery", "thm_2_5", "RadiusTransfer", "NashTransfer",
    "RRstar", "StarCover", "SubseqSmoothSubset", "Thm214Nash", "thm214Nash", "NullEvery",
    "Unif", "LimitRegularFlatGen", "limitRegularFlatGen", "Thm1528NullEvery", "AllPhi",
    "allPhi", "AllDelta", "allDelta", "Cor172", "cor172", "prop173", "Prop173",
    "workingAssumption", "AgeCompat", "StaticChart", "WorldlineBackward",
    "codimTwoTdrrmRowStatic", "regularPartCompactCapture_open"]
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

#print axioms RicciFlow.Bamler.Structure.lemWeakBckwdsPseudoWA_of_flatDevelopment
#print axioms RicciFlow.Bamler.Structure.centredBlowDownSubseqEntropy_of_childrenWA
#print axioms RicciFlow.Bamler.Structure.centredSplitStaticEntropyLimit_of_flatDevelopment
#print axioms RicciFlow.Bamler.Structure.centredSplitStaticEntropyLimit_four_of_flatDevelopment

#banned_scan RicciFlow.Bamler.Structure.lemWeakBckwdsPseudoWA_of_flatDevelopment
#banned_scan RicciFlow.Bamler.Structure.centredBlowDownSubseqEntropy_of_childrenWA
#banned_scan RicciFlow.Bamler.Structure.centredSplitStaticEntropyLimit_four_of_flatDevelopment
