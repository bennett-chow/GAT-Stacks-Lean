import RicciFlow.Bamler.Structure.Thm1550EntropyLocalLinesScale

/-! Audit (Lane C): M2 `Thm1550EntropyLocalLinesStatement` (Theorem 15.50 (v), local lines at equal
entropy). `thm1550EntropyLocalLines_of_children` closes it over six children; three are proved
here (`thm1550EntropyScale`, `thm1550SingularNullAe`, `thm1550CompactLineChaining`) and
`thm1550EntropyLocalLines_of_open` closes it over the three open ones
(`Thm1550NashIntegrableStatement`, `Thm1550EntropyBallStatement`,
`Thm1550LocalUniformLinesStatement`). Axioms and banned-fragment closure scan (the fragment list
of `BallCaptureAudit004.lean`, which includes `Box210NullEvery`). -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.thm1550EntropyLocalLines_of_open
#print axioms RicciFlow.Bamler.Structure.thm1550EntropyLocalLines_of_children
#print axioms RicciFlow.Bamler.Structure.thm1550EntropyScale
#print axioms RicciFlow.Bamler.Structure.thm1550SingularNullAe
#print axioms RicciFlow.Bamler.Structure.thm1550CompactLineChaining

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


#banned_scan RicciFlow.Bamler.Structure.thm1550EntropyLocalLines_of_open
#banned_scan RicciFlow.Bamler.Structure.thm1550EntropyLocalLines_of_children
#banned_scan RicciFlow.Bamler.Structure.thm1550EntropyScale
#banned_scan RicciFlow.Bamler.Structure.thm1550SingularNullAe
#banned_scan RicciFlow.Bamler.Structure.thm1550CompactLineChaining

/-! Reference scans: the allowed inputs `limitRowRegularStar` (`ℛ ⊆ ℛ*`), Theorem 15.45(c)′
`nashSmallScaleLowerBound'_proved` and `limitPointedNashRestrict`, used by
`thm1550EntropyScale`. -/

#banned_scan RicciFlow.Bamler.Structure.limitRowRegularStar
#banned_scan RicciFlow.Bamler.Structure.nashSmallScaleLowerBound'_proved
#banned_scan RicciFlow.Bamler.Structure.limitPointedNashRestrict
