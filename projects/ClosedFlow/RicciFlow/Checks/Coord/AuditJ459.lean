import RicciFlow.Bamler.Structure.WindowChartOrbitLocalProof
import RicciFlow.Bamler.Structure.WorkingAssumptionTwoProved
import RicciFlow.Bamler.Structure.Prop161Proved

/-! J459 independent audit (scratch; not for the repository). Read-only checks of the three
general-`n` headlines of `WindowChartOrbitLocalProof.lean`:
1. axioms of the headlines and of the two antecedent dischargers;
2. the elaborated Statement bodies with numeric types shown;
3. that the antecedents `WorkingAssumptionStatement E 2` / `EpsRegCodimTwoDomainStatement E`
   are discharged by the proved theorems (universe-correct);
4. constant-closure scan of each headline for forbidden name fragments and the list of every
   `…Statement…` constant in the closure. -/

set_option autoImplicit false
open RicciFlow.Bamler.Structure

#print axioms centredPastCurvatureDecayGen
#print axioms centredPastFlatChartsGen
#print axioms centredLimitWindowLevelSurvivalGen
#print axioms workingAssumptionTwo
#print axioms epsRegCodimTwoDomain

set_option pp.numericTypes true in
#print CentredPastCurvatureDecayStatementGen
set_option pp.numericTypes true in
#print CentredPastFlatChartsStatementGen
set_option pp.numericTypes true in
#print CentredLimitWindowLevelSurvivalStatementGen
#check @centredPastCurvatureDecayGen
#check @centredPastFlatChartsGen
#check @centredLimitWindowLevelSurvivalGen

section Discharge
universe u uE
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Headline A with the `WorkingAssumptionStatement E 2` antecedent discharged. -/
example {n : ℕ} (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n) :=
  (centredPastFlatChartsGen (E := E) (n := n)) hdim hn
    (workingAssumptionTwo : WorkingAssumptionStatement.{u} E 2)

/-- The curvature decay with the antecedent discharged. -/
example {n : ℕ} (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n) :=
  (centredPastCurvatureDecayGen (E := E) (n := n)) hdim hn
    (workingAssumptionTwo : WorkingAssumptionStatement.{u} E 2)

/-- κ4-Gen with the `EpsRegCodimTwoDomainStatement E` antecedent discharged. -/
example {n : ℕ} [NeZero (Module.finrank ℝ E)]
    [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n) :=
  (centredLimitWindowLevelSurvivalGen (E := E) (n := n))
    (epsRegCodimTwoDomain : EpsRegCodimTwoDomainStatement.{u} E) hdim hn
end Discharge

open Lean Elab Command in
/-- Constant-closure scan: forbidden fragments, and all `Statement` constants. -/
elab "#j459_scan " id:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["NashRowStarCover", "nashRowStarCover", "NashRowOriginalRadius",
    "nashRowOriginalRadius", "Box216", "box216", "BridgeTransport", "bridgeTransport",
    "hessTensorAt", "CanonicalSplittingRegularity", "canonicalSplittingRegularity",
    "LemTdrrm", "lemTdrrm", "HLimGen", "hLimGen", "NashTransfer", "nashTransfer",
    "StarCover", "starCover", "Box210", "BoxThm", "bamStruct", "BamStructBoxes", "Checks",
    "WorkingAssumptionFour", "workingAssumptionFour", "WorkingAssumptionThree",
    "workingAssumptionThree", "Prop171", "prop171", "Prop173", "prop173", "CodimFour", "codimFour"]
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[id.getId]
  let mut hits : Array Name := #[]
  let mut stmts : Array Name := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let s := n.toString
    if frags.any (has s ·) then hits := hits.push n
    if (has s "RicciFlow" || has s "Bamler") && has s "Statement" then stmts := stmts.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  logInfo m!"{id.getId}: closure {seen.size}; fragment hits ({hits.size}): {hits.toList}"
  logInfo m!"{id.getId}: Statement constants ({stmts.size}): {stmts.toList}"

#j459_scan RicciFlow.Bamler.Structure.centredPastCurvatureDecayGen
#j459_scan RicciFlow.Bamler.Structure.centredPastFlatChartsGen
#j459_scan RicciFlow.Bamler.Structure.centredLimitWindowLevelSurvivalGen
