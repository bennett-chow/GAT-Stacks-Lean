import Continuation.SignatureFirstOrderGreen.InnerDerivative
import Continuation.SignatureFirstOrderGreen.NativeIntegration
import Continuation.SignatureCurvaturePotential.InnerRegularity

/-! First-order Green identity for the actual metric connection on original tensors. -/
noncomputable section
open Bundle MeasureTheory DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative (LeviCivita g) ∞ :=
  ⟨metricCov_smooth g isOpen_univ⟩

omit [CompactSpace M] [BoundarylessManifold I M] in
private theorem smooth_covariant_along (g : SmoothRiemannianMetric I M) (s : ℕ)
    (A : Tensor0SField ∞ s (I := I) (M := M))
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) ∞
      (fun x => TotalSpace.mk' (Tensor0SModel s ℝ E) x
        ((LeviCivita g).multilinear s (fun y => A y) x (X x))) := by
  have hA : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E))
      ((∞ : WithTop ℕ∞) + 1) (fun x => TotalSpace.mk' (Tensor0SModel s ℝ E) x (A x)) := by
    simpa only [ENat.coe_top_add_one] using A.contMDiff
  exact contMDiffOn_univ.mp
    (covApply_contMDiffOn (cov := (LeviCivita g).multilinear s) X.contMDiff hA)

/-- Green's first-order identity for the original induced connection and ordered tensor
metric, with the divergence correction given by the original tangent connection trace. -/
theorem integral_inner0S_covariant_eq_neg
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (A B : Tensor0SField ∞ s (I := I) (M := M))
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    (∫ x, inner0S g x s ((LeviCivita g).multilinear s (fun y => A y) x (X x)) (B x)
      ∂riemannianVolumeMeasure I M g) =
      -(∫ x, inner0S g x s (A x) ((LeviCivita g).multilinear s (fun y => B y) x (X x))
        ∂riemannianVolumeMeasure I M g) -
      (∫ x, inner0S g x s (A x) (B x) *
        Geometry.Operator.divergence (LeviCivita g) (fun y => X y) x
        ∂riemannianVolumeMeasure I M g) := by
  let _ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hA := smooth_covariant_along g s A X
  have hB := smooth_covariant_along g s B X
  have hleft := (contMDiff_inner0S g _ _ hA B.contMDiff).continuous
  have hright := (contMDiff_inner0S g _ _ A.contMDiff hB).continuous
  have hli : Integrable
      (fun x => inner0S g x s ((LeviCivita g).multilinear s (fun y => A y) x (X x)) (B x))
      (riemannianVolumeMeasure I M g) :=
    hleft.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hri : Integrable
      (fun x => inner0S g x s (A x) ((LeviCivita g).multilinear s (fun y => B y) x (X x)))
      (riemannianVolumeMeasure I M g) :=
    hright.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mvfderiv_eq_neg_integral_mul_divergence_LeviCivita g
    (fun x => inner0S g x s (A x) (B x))
    (contMDiff_inner0S g _ _ A.contMDiff B.contMDiff) X
  have he (x : M) := mvfderiv_inner0S (LeviCivita g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) s A B x (X x)
  rw [integral_congr_ae (Filter.Eventually.of_forall he), integral_add hli hri] at h
  linarith

end DifferentialGeometry.Tensor0SBundle
