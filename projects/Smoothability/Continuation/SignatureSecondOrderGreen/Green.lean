import Continuation.SignatureSecondOrderGreen.Divergence

/-! Second-order Green identities on the original covariant tensor bundle and metric volume. -/
noncomputable section
open Bundle MeasureTheory DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Green's identity for the original rough Laplacian, ordered tensor metric and volume. -/
theorem integral_inner0S_metricNabla0S_eq_neg (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A B : Tensor0SField ∞ s (I := I) (M := M)) :
    (∫ x, inner0S g x (s + 1) (metricNabla0S g A x) (metricNabla0S g B x)
      ∂riemannianVolumeMeasure I M g) =
      -(∫ x, inner0S g x s (roughLap0SField g A x) (B x)
        ∂riemannianVolumeMeasure I M g) := by
  let _ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hr : Integrable (fun x => inner0S g x s (roughLap0SField g A x) (B x))
      (riemannianVolumeMeasure I M g) :=
    (contMDiff_inner0S g _ _ (roughLap0SField g A).contMDiff B.contMDiff).continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd : Integrable
      (fun x => inner0S g x (s + 1) (metricNabla0S g A x) (metricNabla0S g B x))
      (riemannianVolumeMeasure I M g) :=
    (contMDiff_inner0S g _ _ (metricNabla0S g A).contMDiff
      (metricNabla0S g B).contMDiff).continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_divergence_LeviCivita_eq_zero g (tensorDirichletCurrent g A B)
  rw [integral_congr_ae (Filter.Eventually.of_forall
    (divergence_tensorDirichletCurrent g A B)), integral_add hr hd] at h
  linarith

/-- The original rough Laplacian is symmetric on genuine smooth tensor sections. -/
theorem integral_inner0S_roughLap0SField_symm (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A B : Tensor0SField ∞ s (I := I) (M := M)) :
    (∫ x, inner0S g x s (roughLap0SField g A x) (B x)
      ∂riemannianVolumeMeasure I M g) =
      ∫ x, inner0S g x s (A x) (roughLap0SField g B x)
        ∂riemannianVolumeMeasure I M g := by
  have hAB := integral_inner0S_metricNabla0S_eq_neg g A B
  have hBA := integral_inner0S_metricNabla0S_eq_neg g B A
  have hd : (∫ x, inner0S g x (s + 1) (metricNabla0S g A x) (metricNabla0S g B x)
      ∂riemannianVolumeMeasure I M g) =
      ∫ x, inner0S g x (s + 1) (metricNabla0S g B x) (metricNabla0S g A x)
        ∂riemannianVolumeMeasure I M g :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => inner0S_symm g x _ _)
  have hr : (∫ x, inner0S g x s (roughLap0SField g B x) (A x)
      ∂riemannianVolumeMeasure I M g) =
      ∫ x, inner0S g x s (A x) (roughLap0SField g B x)
        ∂riemannianVolumeMeasure I M g :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => inner0S_symm g x _ _)
  linarith

end DifferentialGeometry.Tensor0SBundle
