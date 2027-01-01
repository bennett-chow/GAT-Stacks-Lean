import IndexTheory.Index.HermitianSupportedL2Pairing
import IndexTheory.Index.SpinorDiracVariationCompact4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.SupportedVariationPairing4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionLocalL2 HermitianScalarMultiplier
open VariationCompact4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem smoothMultiplier_positiveVariation_of_eq_one
    (γ : SmoothRealOneForm (I := I) (M := M)) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)
    (he : ∀ x, γ x ≠ 0 → η x = 1) (s : PositiveSmoothL2 C g) :
    smoothMultiplier I (riemannianVolumeMeasure I M g) hη
      (positiveVariationSmooth g q hm hq γ s) = positiveVariationSmooth g q hm hq γ s := by
  apply ContMDiffSection.ext
  intro x
  change η x • toSection I (riemannianVolumeMeasure I M g)
      (positiveVariationSmooth g q hm hq γ s) x =
    toSection I (riemannianVolumeMeasure I M g) (positiveVariationSmooth g q hm hq γ s) x
  by_cases hx : γ x = 0
  · have hz : bundleSymbolPlus (C := C) g q x (γ x)
        (toSection I (riemannianVolumeMeasure I M g) s x) = 0 := by
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      have hn := norm_bundleSymbolPlus_sq (C := C) g q x (γ x)
        (toSection I (riemannianVolumeMeasure I M g) s x)
      simpa only [hx, zero_apply, zero_mul] using hn
    rw [positiveVariationSmooth_apply, hz, smul_zero, smul_zero]
  · rw [he x hx, one_smul]

/-- Actual fixed smooth variation is supported through its original completed
scalar multiplier, derived by the SAME original smooth spinor density. -/
theorem multiplier_positiveVariationL2_of_eq_one
    (γ : SmoothRealOneForm (I := I) (M := M)) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)
    (he : ∀ x, γ x ≠ 0 → η x = 1) (u : PositiveL2Space C g) :
    multiplierL2 I (riemannianVolumeMeasure I M g) hη
      (positiveVariationL2 g q hm hq γ u) = positiveVariationL2 g q hm hq γ u := by
  apply isClosed_property (denseRange_positiveSmoothEmbedding C g)
    (isClosed_eq ((multiplierL2 I (riemannianVolumeMeasure I M g) hη).continuous.comp
      (positiveVariationL2 g q hm hq γ).continuous)
      (positiveVariationL2 g q hm hq γ).continuous)
  intro s
  change multiplierL2 I (riemannianVolumeMeasure I M g) hη
    (positiveVariationL2 g q hm hq γ (positiveSmoothEmbedding C g s)) = _
  rw [positiveVariationL2_smooth]
  exact (multiplierL2_smooth (F := negativeSpinors) (V := C.negativeCore.Fiber)
    I (riemannianVolumeMeasure I M g) hη (positiveVariationSmooth g q hm hq γ s)).trans
    (congrArg (negativeSmoothEmbedding C g)
      (smoothMultiplier_positiveVariation_of_eq_one g q hm hq γ hη he s))

/-- Exact supported local pairing for arbitrary completed spinors, with the
actual normalized variation and the original manifold measure. -/
theorem inner_positiveVariationL2_localL2
    (γ : SmoothRealOneForm (I := I) (M := M)) (b : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)
    (hb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (he : ∀ x, γ x ≠ 0 → η x = 1)
    (u : PositiveL2Space C g) (v : NegativeL2Space C g) :
    inner ℂ (positiveVariationL2 g q hm hq γ u) v =
      inner ℂ (localL2 I (riemannianVolumeMeasure I M g) b
        (positiveVariationL2 g q hm hq γ u))
        (localL2 I (riemannianVolumeMeasure I M g) b v) := by
  have h := HermitianSupportedL2Pairing.inner_multiplierL2_localL2
    (F := negativeSpinors) (V := C.negativeCore.Fiber) I
    (riemannianVolumeMeasure I M g) b hη hb (positiveVariationL2 g q hm hq γ u) v
  rw [multiplier_positiveVariationL2_of_eq_one g q hm hq γ hη he u] at h
  exact h

private theorem smoothMultiplier_negativeVariation_of_eq_one
    (γ : SmoothRealOneForm (I := I) (M := M)) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)
    (he : ∀ x, γ x ≠ 0 → η x = 1) (s : NegativeSmoothL2 C g) :
    smoothMultiplier I (riemannianVolumeMeasure I M g) hη
      (negativeVariationSmooth g q hm hq γ s) = negativeVariationSmooth g q hm hq γ s := by
  apply ContMDiffSection.ext
  intro x
  change η x • toSection I (riemannianVolumeMeasure I M g)
      (negativeVariationSmooth g q hm hq γ s) x =
    toSection I (riemannianVolumeMeasure I M g) (negativeVariationSmooth g q hm hq γ s) x
  by_cases hx : γ x = 0
  · have hz : bundleSymbolMinus (C := C) g q x (γ x)
        (toSection I (riemannianVolumeMeasure I M g) s x) = 0 := by
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      have hn := norm_bundleSymbolMinus_sq (C := C) g q x (γ x)
        (toSection I (riemannianVolumeMeasure I M g) s x)
      simpa only [hx, zero_apply, zero_mul] using hn
    rw [negativeVariationSmooth_apply, hz, smul_zero, smul_zero]
  · rw [he x hx, one_smul]

/-- Actual fixed smooth variation is supported through its original completed
scalar multiplier, derived by the SAME original smooth spinor density. -/
theorem multiplier_negativeVariationL2_of_eq_one
    (γ : SmoothRealOneForm (I := I) (M := M)) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)
    (he : ∀ x, γ x ≠ 0 → η x = 1) (u : NegativeL2Space C g) :
    multiplierL2 I (riemannianVolumeMeasure I M g) hη
      (negativeVariationL2 g q hm hq γ u) = negativeVariationL2 g q hm hq γ u := by
  apply isClosed_property (denseRange_negativeSmoothEmbedding C g)
    (isClosed_eq ((multiplierL2 I (riemannianVolumeMeasure I M g) hη).continuous.comp
      (negativeVariationL2 g q hm hq γ).continuous)
      (negativeVariationL2 g q hm hq γ).continuous)
  intro s
  change multiplierL2 I (riemannianVolumeMeasure I M g) hη
    (negativeVariationL2 g q hm hq γ (negativeSmoothEmbedding C g s)) = _
  rw [negativeVariationL2_smooth]
  exact (multiplierL2_smooth (F := positiveSpinors) (V := C.positiveCore.Fiber)
    I (riemannianVolumeMeasure I M g) hη (negativeVariationSmooth g q hm hq γ s)).trans
    (congrArg (positiveSmoothEmbedding C g)
      (smoothMultiplier_negativeVariation_of_eq_one g q hm hq γ hη he s))

/-- Exact supported local pairing for arbitrary completed spinors, with the
actual normalized variation and the original manifold measure. -/
theorem inner_negativeVariationL2_localL2
    (γ : SmoothRealOneForm (I := I) (M := M)) (b : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)
    (hb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (he : ∀ x, γ x ≠ 0 → η x = 1)
    (u : NegativeL2Space C g) (v : PositiveL2Space C g) :
    inner ℂ (negativeVariationL2 g q hm hq γ u) v =
      inner ℂ (localL2 I (riemannianVolumeMeasure I M g) b
        (negativeVariationL2 g q hm hq γ u))
        (localL2 I (riemannianVolumeMeasure I M g) b v) := by
  have h := HermitianSupportedL2Pairing.inner_multiplierL2_localL2
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I
    (riemannianVolumeMeasure I M g) b hη hb (negativeVariationL2 g q hm hq γ u) v
  rw [multiplier_negativeVariationL2_of_eq_one g q hm hq γ hη he u] at h
  exact h
end IndexTheory.Index.Spin4.SupportedVariationPairing4
