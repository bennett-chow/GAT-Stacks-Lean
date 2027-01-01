import IndexTheory.Index.SpinorVariationH3Bound4
import IndexTheory.Index.SpinorWeakLocalization4
noncomputable section
set_option maxHeartbeats 3000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.RoughVariationScalarCommutation4
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH3Real
open scoped Manifold ContDiff Topology
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open Spin4 Spin4.VariationUniform4 Spin4.VariationCompact4 Spin4.VariationWeitzenbock4
variable {κ : Type*} {C : SpinCCocycle4 I M κ}
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [SigmaCompactSpace M] [BoundarylessManifold I M]
private local instance originalCoefficientModule :
    Module ℝ (realH3Subspace Q ρ a b ha hb) :=
  (realH3InnerProductSpace Q ρ a b ha hb).toNormedSpace.toModule
private local instance originalCoefficientNormedSpace :
    NormedSpace ℝ (realH3Subspace Q ρ a b ha hb) :=
  (realH3InnerProductSpace Q ρ a b ha hb).toNormedSpace
private local instance originalCoefficientSMul :
    SMul ℝ (realH3Subspace Q ρ a b ha hb) :=
  (originalCoefficientModule Q ρ a b ha hb).toDistribMulAction.toMulAction.toSemigroupAction.toSMul
private local instance originalCoefficientBoundedSMul :
    IsBoundedSMul ℝ (realH3Subspace Q ρ a b ha hb) :=
  @NormedSpace.toIsBoundedSMul ℝ _ _ _ (originalCoefficientNormedSpace Q ρ a b ha hb)

open IndexTheory.Index.SpinorVariationH3Bound4
open HermitianScalarMultiplier HermitianSectionL2 Spin4.WeakDirac4
variable {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)

/-- The actual smooth normalized determinant variation commutes with a real smooth scalar. -/
theorem positiveVariationSmooth_scalar
    (γ : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g) :
    positiveVariationSmooth g q hm hq γ (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s) =
      smoothMultiplier I (riemannianVolumeMeasure I M g) hχ (positiveVariationSmooth g q hm hq γ s) := by
  apply ContMDiffSection.ext
  intro x
  change toSection I (riemannianVolumeMeasure I M g)
    (positiveVariationSmooth g q hm hq γ (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) x =
    toSection I (riemannianVolumeMeasure I M g)
      (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ (positiveVariationSmooth g q hm hq γ s)) x
  simp only [positiveVariationSmooth_apply, smoothMultiplier_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
  exact smul_comm _ _ _

/-- The same commutation on the original L2 completion, proved by original smooth density. -/
theorem positiveVariationL2_scalar
    (γ : SmoothRealOneForm (I := I) (M := M)) (u : PositiveL2Space C g) :
    positiveVariationL2 g q hm hq γ (multiplierL2 I (riemannianVolumeMeasure I M g) hχ u) =
      multiplierL2 I (riemannianVolumeMeasure I M g) hχ (positiveVariationL2 g q hm hq γ u) := by
  apply isClosed_property (denseRange_positiveSmoothEmbedding C g)
    (isClosed_eq
      ((positiveVariationL2 g q hm hq γ).continuous.comp
        (multiplierL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I (riemannianVolumeMeasure I M g) hχ).continuous)
      ((multiplierL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I (riemannianVolumeMeasure I M g) hχ).continuous.comp
        (positiveVariationL2 g q hm hq γ).continuous))
  intro s
  change positiveVariationL2 g q hm hq γ (multiplierL2 I (riemannianVolumeMeasure I M g) hχ (positiveSmoothEmbedding C g s)) =
    multiplierL2 I (riemannianVolumeMeasure I M g) hχ (positiveVariationL2 g q hm hq γ (positiveSmoothEmbedding C g s))
  calc
    _ = positiveVariationL2 g q hm hq γ (positiveSmoothEmbedding C g (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) :=
      congrArg (positiveVariationL2 g q hm hq γ)
        (multiplierL2_smooth (F := positiveSpinors) (V := C.positiveCore.Fiber) I (riemannianVolumeMeasure I M g) hχ s)
    _ = negativeSmoothEmbedding C g (positiveVariationSmooth g q hm hq γ (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) :=
      positiveVariationL2_smooth g q hm hq γ _
    _ = negativeSmoothEmbedding C g (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ (positiveVariationSmooth g q hm hq γ s)) :=
      congrArg (negativeSmoothEmbedding C g) (positiveVariationSmooth_scalar q hm hq hχ γ s)
    _ = multiplierL2 I (riemannianVolumeMeasure I M g) hχ (negativeSmoothEmbedding C g (positiveVariationSmooth g q hm hq γ s)) :=
      (multiplierL2_smooth (F := negativeSpinors) (V := C.negativeCore.Fiber) I (riemannianVolumeMeasure I M g) hχ _).symm
    _ = _ := congrArg (multiplierL2 I (riemannianVolumeMeasure I M g) hχ) (positiveVariationL2_smooth g q hm hq γ s).symm

/-- Every original real-H3 coefficient variation commutes with the actual scalar L2 map.
No pointwise representative or supplied product identity is assumed. -/
theorem positiveVariationH3_scalar (β : realH3Subspace Q ρ a b ha hb)
    (u : PositiveL2Space C g) :
    positiveVariationH3 Q ρ a b ha hb q hm hq β (multiplierL2 I (riemannianVolumeMeasure I M g) hχ u) =
      multiplierL2 I (riemannianVolumeMeasure I M g) hχ (positiveVariationH3 Q ρ a b ha hb q hm hq β u) := by
  apply isClosed_property (denseRange_realSmoothH3 Q ρ a b ha hb)
    (isClosed_eq
      ((positiveVariationH3 Q ρ a b ha hb q hm hq).continuous.clm_apply continuous_const)
      ((multiplierL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I (riemannianVolumeMeasure I M g) hχ).continuous.comp
        ((positiveVariationH3 Q ρ a b ha hb q hm hq).continuous.clm_apply continuous_const)))
  intro γ
  exact (congrArg (fun T : PositiveL2Space C g →L[ℂ] NegativeL2Space C g =>
      T (multiplierL2 I (riemannianVolumeMeasure I M g) hχ u))
      (positiveVariationH3_smooth Q ρ a b ha hb q hm hq γ)).trans
    ((positiveVariationL2_scalar q hm hq hχ γ u).trans
      (congrArg (multiplierL2 I (riemannianVolumeMeasure I M g) hχ)
        (congrArg (fun T : PositiveL2Space C g →L[ℂ] NegativeL2Space C g => T u)
          (positiveVariationH3_smooth Q ρ a b ha hb q hm hq γ)).symm))

/-- The actual smooth normalized determinant variation commutes with a real smooth scalar. -/
theorem negativeVariationSmooth_scalar
    (γ : SmoothRealOneForm (I := I) (M := M)) (s : NegativeSmoothL2 C g) :
    negativeVariationSmooth g q hm hq γ (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s) =
      smoothMultiplier I (riemannianVolumeMeasure I M g) hχ (negativeVariationSmooth g q hm hq γ s) := by
  apply ContMDiffSection.ext
  intro x
  change toSection I (riemannianVolumeMeasure I M g)
    (negativeVariationSmooth g q hm hq γ (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) x =
    toSection I (riemannianVolumeMeasure I M g)
      (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ (negativeVariationSmooth g q hm hq γ s)) x
  simp only [negativeVariationSmooth_apply, smoothMultiplier_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
  exact smul_comm _ _ _

/-- The same commutation on the original L2 completion, proved by original smooth density. -/
theorem negativeVariationL2_scalar
    (γ : SmoothRealOneForm (I := I) (M := M)) (u : NegativeL2Space C g) :
    negativeVariationL2 g q hm hq γ (multiplierL2 I (riemannianVolumeMeasure I M g) hχ u) =
      multiplierL2 I (riemannianVolumeMeasure I M g) hχ (negativeVariationL2 g q hm hq γ u) := by
  apply isClosed_property (denseRange_negativeSmoothEmbedding C g)
    (isClosed_eq
      ((negativeVariationL2 g q hm hq γ).continuous.comp
        (multiplierL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I (riemannianVolumeMeasure I M g) hχ).continuous)
      ((multiplierL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I (riemannianVolumeMeasure I M g) hχ).continuous.comp
        (negativeVariationL2 g q hm hq γ).continuous))
  intro s
  change negativeVariationL2 g q hm hq γ (multiplierL2 I (riemannianVolumeMeasure I M g) hχ (negativeSmoothEmbedding C g s)) =
    multiplierL2 I (riemannianVolumeMeasure I M g) hχ (negativeVariationL2 g q hm hq γ (negativeSmoothEmbedding C g s))
  calc
    _ = negativeVariationL2 g q hm hq γ (negativeSmoothEmbedding C g (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) :=
      congrArg (negativeVariationL2 g q hm hq γ)
        (multiplierL2_smooth (F := negativeSpinors) (V := C.negativeCore.Fiber) I (riemannianVolumeMeasure I M g) hχ s)
    _ = positiveSmoothEmbedding C g (negativeVariationSmooth g q hm hq γ (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ s)) :=
      negativeVariationL2_smooth g q hm hq γ _
    _ = positiveSmoothEmbedding C g (smoothMultiplier I (riemannianVolumeMeasure I M g) hχ (negativeVariationSmooth g q hm hq γ s)) :=
      congrArg (positiveSmoothEmbedding C g) (negativeVariationSmooth_scalar q hm hq hχ γ s)
    _ = multiplierL2 I (riemannianVolumeMeasure I M g) hχ (positiveSmoothEmbedding C g (negativeVariationSmooth g q hm hq γ s)) :=
      (multiplierL2_smooth (F := positiveSpinors) (V := C.positiveCore.Fiber) I (riemannianVolumeMeasure I M g) hχ _).symm
    _ = _ := congrArg (multiplierL2 I (riemannianVolumeMeasure I M g) hχ) (negativeVariationL2_smooth g q hm hq γ s).symm

/-- Every original real-H3 coefficient variation commutes with the actual scalar L2 map.
No pointwise representative or supplied product identity is assumed. -/
theorem negativeVariationH3_scalar (β : realH3Subspace Q ρ a b ha hb)
    (u : NegativeL2Space C g) :
    negativeVariationH3 Q ρ a b ha hb q hm hq β (multiplierL2 I (riemannianVolumeMeasure I M g) hχ u) =
      multiplierL2 I (riemannianVolumeMeasure I M g) hχ (negativeVariationH3 Q ρ a b ha hb q hm hq β u) := by
  apply isClosed_property (denseRange_realSmoothH3 Q ρ a b ha hb)
    (isClosed_eq
      ((negativeVariationH3 Q ρ a b ha hb q hm hq).continuous.clm_apply continuous_const)
      ((multiplierL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I (riemannianVolumeMeasure I M g) hχ).continuous.comp
        ((negativeVariationH3 Q ρ a b ha hb q hm hq).continuous.clm_apply continuous_const)))
  intro γ
  exact (congrArg (fun T : NegativeL2Space C g →L[ℂ] PositiveL2Space C g =>
      T (multiplierL2 I (riemannianVolumeMeasure I M g) hχ u))
      (negativeVariationH3_smooth Q ρ a b ha hb q hm hq γ)).trans
    ((negativeVariationL2_scalar q hm hq hχ γ u).trans
      (congrArg (multiplierL2 I (riemannianVolumeMeasure I M g) hχ)
        (congrArg (fun T : NegativeL2Space C g →L[ℂ] PositiveL2Space C g => T u)
          (negativeVariationH3_smooth Q ρ a b ha hb q hm hq γ)).symm))

end IndexTheory.Index.RoughVariationScalarCommutation4
