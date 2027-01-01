import RicciFlow.Bamler.Structure.LimitRowGlueChartGramSymmPos

/-! Audit (Lane C): axioms, constant closure and frozen binders of
`limitRowGlueChartGramSymmPos`, scanned for the banned and frontier name fragments. -/

open Set Manifold DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open Bamler Bamler.MetricFlow RicciFlow.Bamler.Structure
open scoped Manifold

#print axioms RicciFlow.Bamler.Structure.limitRowGlueChartGramSymmPos

open Lean Elab Command in
/-- Scan the constant closure of a declaration for banned fragments; print the hits. -/
elab "#chartgram_closure_scan " id:ident : command => do
  let env ← getEnv
  let bad : List String := ["Box210NullEvery", "NashTransfer", "Cor172", "1580", "Gen'_of",
    "RadiusTransfer", "Thm214Nash", "StarCover", "SubseqSmooth", "Thm1528NullEvery",
    "LimitRegularFlat", "LimitRowAlongCapture", "Subconverge", "Cor_RRstar", "sorry",
    "hBoot", "ConeSliceLimit", "FlatLimitScalar", "Prop171Other", "TwoSplitConeLink",
    "bamStruct_thm_2_5"]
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

#chartgram_closure_scan RicciFlow.Bamler.Structure.limitRowGlueChartGramSymmPos

/-- The binders of the frozen statement, restated verbatim at universe `0`. -/
example : ∀ {I : Set ℝ} (F : MetricFlow.{0} I) (c : F.RegularChart),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ q : ℝ × EuclideanSpace ℝ (Fin c.dim), q.2 ∈ c'.target →
      (∀ i j, lrstChartGram c c' q i j = lrstChartGram c c' q j i) ∧
      ∀ x : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) → ℝ, x ≠ 0 →
        0 < ∑ i, ∑ j, x i * lrstChartGram c c' q i j * x j :=
  limitRowGlueChartGramSymmPos.{0}

example : LimitRowGlueChartGramSymmPosStatement.{0} := limitRowGlueChartGramSymmPos.{0}
