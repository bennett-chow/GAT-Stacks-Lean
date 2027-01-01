import RicciFlow.Bamler.Structure.CodimTwoTdrrmQBoundLocalProof

/-! Audit (Lane C): the Claim `eq_tdrrm_q_bound` through the local floor. Axioms, standard
banned fragments (with residual against `limitRowRegularStar`), route fragments and the
working-assumption constants of the closures. -/

set_option linter.style.longLine false

open Lean Elab Command in
/-- Closure of a constant. -/
def qblClosure (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  return seen

open Lean Elab Command in
/-- Project constants of the closure containing a fragment, minus the closure of `except`. -/
def qblHits (env : Environment) (root : Name) (frags : List String) (except : Array Name)
    (skip : List String := []) : Array Name := Id.run do
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let allowed := qblClosure env except
  let mut hits : Array Name := #[]
  for n in (qblClosure env #[root]).toList do
    let s := n.toString
    if (has s "RicciFlow" || has s "Bamler") && frags.any (has s ·) &&
        !(skip.any (has s ·)) && !(allowed.contains n) then hits := hits.push n
  return hits

/-- The standard banned fragments. -/
def qblBanned : List String := ["Box210NullEvery", "thm_2_5", "RadiusTransfer", "NashTransfer",
  "RRstar", "StarCover", "SubseqSmoothSubset", "Thm214Nash", "thm214Nash", "NullEvery",
  "Unif", "LimitRegularFlatGen", "limitRegularFlatGen", "LimitFromStrongSplitting",
  "limitFromStrongSplitting", "Thm1550", "thm1550", "WorkingAssumption", "workingAssumption",
  "EpsRegCodimTwo", "epsRegCodimTwo", "Prop161", "prop161", "WindowNull"]

/-- The route fragments that must be absent. -/
def qblRoute : List String := ["RowSplitLarge", "rowSplitLarge", "StaticRadiusTransfer",
  "staticRadiusTransfer", "RowShift", "rowShift", "Shift", "shift", "ForwardReach",
  "forwardReach", "Worldline", "worldline", "AgeCompat", "ageCompat", "StaticChart",
  "staticChart", "limitRegularFlat", "LimitRegularFlat", "regularPartCompactCapture_open"]

open Lean Elab Command in
/-- Report the closure scans of one constant. -/
elab "#qbl_scan " id:ident : command => do
  let env ← getEnv
  let r := id.getId
  logInfo m!"{r}: closure {(qblClosure env #[r]).size}"
  logInfo m!"banned-fragment hits: {(qblHits env r qblBanned #[] ["Uniform"]).toList}"
  logInfo m!"banned residual vs limitRowRegularStar: {(qblHits env r qblBanned
    #[`RicciFlow.Bamler.Structure.limitRowRegularStar] ["Uniform"]).toList}"
  logInfo m!"route-fragment hits (shiftStart excluded): {(qblHits env r qblRoute #[]
    ["shiftStart"]).toList}"
  logInfo m!"route-fragment hits incl. shiftStart: {(qblHits env r qblRoute #[]).size}"
  logInfo m!"working-assumption constants: {(qblHits env r
    ["orkingAssumption"] #[]).toList}"

#print axioms RicciFlow.Bamler.Structure.codimTwoTdrrmRowSplitSmall
#print axioms RicciFlow.Bamler.Structure.codimTwoTdrrmQBound_of_local
#print axioms RicciFlow.Bamler.Structure.codimTwoTdrrmQBoundConclusion_of_local

#qbl_scan RicciFlow.Bamler.Structure.codimTwoTdrrmQBound_of_local
#qbl_scan RicciFlow.Bamler.Structure.codimTwoTdrrmQBoundConclusion_of_local

open Lean Elab Command in
/-- Attribute the `Worldline` / `worldline` constants of the closure of one input. -/
elab "#qbl_worldline " id:ident : command => do
  let env ← getEnv
  let r := id.getId
  let hits := qblHits env r ["Worldline", "worldline"] #[]
  logInfo m!"{r}: worldline hits {hits.size}: {hits.toList}"

#qbl_worldline RicciFlow.Bamler.Structure.codimTwoTdrrmRowSplitSmall
#qbl_worldline RicciFlow.Bamler.Structure.codimTwoTdrrmRowTransport_ofRatio
#qbl_worldline RicciFlow.Bamler.Structure.codimTwoTdrrmRowRadialMass_ofRatio
#qbl_worldline RicciFlow.Bamler.Structure.codimTwoTdrrmRowEntropyFloor_ofRatio
#qbl_worldline RicciFlow.Bamler.Structure.codimTwoTdrrmRowStatic_ofRatio
#qbl_worldline RicciFlow.Bamler.Structure.workingAssumptionOne
#qbl_worldline RicciFlow.Bamler.Structure.codimTwoTdrrmBallCompact_of_children
#qbl_worldline RicciFlow.Bamler.Structure.codimTwoBadRowRegularScaleSubconverge
#qbl_worldline RicciFlow.Bamler.Structure.codimTwoBadRowRegularScaleLimitCompact
#qbl_worldline RicciFlow.Bamler.Structure.codimTwoBadRowSliceLimitUnique
#qbl_worldline RicciFlow.Bamler.Structure.codimTwoTdrrm_energy_identity
