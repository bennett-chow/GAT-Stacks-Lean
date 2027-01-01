import Continuation.SignatureFirstOrderGreen.ScalarIntegration
import Continuation.SignatureVolumeIntegral.Volume
import Continuation.SignatureScalarProduct.Scalar

/-! Integration by parts for the original Koszul connection and original metric volume. -/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The trace of the original metric connection integrates to zero against the
original partition-defined volume on a compact manifold without boundary. -/
theorem integral_divergence_LeviCivita_eq_zero (g : SmoothRiemannianMetric I M)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    (∫ x, Geometry.Operator.divergence (LeviCivita g) (fun y => X y) x
      ∂riemannianVolumeMeasure I M g) = 0 := by
  simp only [Geometry.Operator.divergence]
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  rw [riemannianVolumeMeasure_eq_riemannianVolume g]
  have he (x : M) : LinearMap.trace ℝ (TangentSpace I x)
      (LeviCivita g (fun y => X y) x).toLinearMap =
        TauCeti.Manifold.divergence I (fun y => X y) x := by
    rw [LeviCivita_eq_current_on_differentiable g _ x X.mdifferentiableAt]
    rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall he)]
  exact TauCeti.integral_divergence_eq_zero_of_compact (fun y => X y) X.contMDiff

/-- The original metric connection gives the scalar directional integration-by-parts law
for the original volume, without a Spin structure or a positive-rank assumption. -/
theorem integral_mvfderiv_eq_neg_integral_mul_divergence_LeviCivita
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    (∫ x, mvfderiv I f x (X x) ∂riemannianVolumeMeasure I M g) =
      -(∫ x, f x * Geometry.Operator.divergence (LeviCivita g) (fun y => X y) x
        ∂riemannianVolumeMeasure I M g) := by
  simp only [Geometry.Operator.divergence]
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  rw [riemannianVolumeMeasure_eq_riemannianVolume g]
  have he (x : M) : f x * TauCeti.Manifold.divergence I (fun y => X y) x =
      f x * LinearMap.trace ℝ (TangentSpace I x)
        (LeviCivita g (fun y => X y) x).toLinearMap := by
    rw [LeviCivita_eq_current_on_differentiable g _ x X.mdifferentiableAt]
    rfl
  rw [← integral_congr_ae (Filter.Eventually.of_forall he)]
  exact TauCeti.integral_mvfderiv_eq_neg_integral_mul_divergence f hf
    (fun y => X y) X.contMDiff

end DifferentialGeometry.Geometry.Connection
