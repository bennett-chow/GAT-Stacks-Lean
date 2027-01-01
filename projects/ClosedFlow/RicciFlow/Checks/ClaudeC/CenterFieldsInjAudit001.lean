import RicciFlow.Bamler.Structure.LimitRowGlueCenterFieldsInj

/-! Audit (Lane C): axioms, constant closure and frozen binders of
`limitRowGlueCenterFieldsInj`, scanned for the banned and frontier name fragments. -/

set_option autoImplicit false
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology

#print axioms RicciFlow.Bamler.Structure.limitRowGlueCenterFieldsInj

open Lean Elab Command in
/-- Scan the constant closure of a declaration for banned fragments; print the hits. -/
elab "#centerfieldsinj_closure_scan " id:ident : command => do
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

#centerfieldsinj_closure_scan RicciFlow.Bamler.Structure.limitRowGlueCenterFieldsInj

/-- The binders of the frozen statement, restated verbatim at universe `0`. -/
example (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{0} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ,
        ∀ Θ : A.ι → ∀ (c : R.flow.RegularChart)
            (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
            c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
            ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim),
        LrgcfThetaGood A Θ →
        ∀ rp : A.ι → ℕ → R.flow.SpaceTime → R.flow.SpaceTime,
        (∀ α k x, ((rp α k x).time : ℝ) = x.time) → LrgcfChartIdentity A Θ rp →
        LrgcfLocal A rp →
        ∀ α, ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ A.dom α →
          ∀ᶠ k in atTop, ∀ x ∈ K, ∀ y ∈ K, (x.time : ℝ) = y.time → rp α k x = rp α k y →
            x = y :=
  limitRowGlueCenterFieldsInj (E := E)

example (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    LimitRowGlueCenterFieldsInjStatement.{0, 0} E :=
  limitRowGlueCenterFieldsInj (E := E)
