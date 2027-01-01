import Continuation.SignatureScalarHessian.Comparison
import Continuation.SignatureScalarProduct.ScalarLaplacian
import Continuation.SignatureNormalDensityJets.RicciComparison
import Continuation.SignatureScalarCurvature.ScalarCurvature

/-! The original scalar Laplacian and Ricci traces in the actual smooth orthonormal frame. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry
open Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace Operator

theorem laplacian_eq_sum_abstractHessian
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) :
    laplacian (LeviCivita g) g f x =
      ∑ i : Fin (Module.finrank ℝ E),
        abstractHessian g f x (smoothOrthoFrame g x i x) (smoothOrthoFrame g x i x) := by
  have hσ : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) 2 (T% f) x :=
    (contMDiffAt_section (F := ℝ) (E := Bundle.Trivial M ℝ) x).mpr hf
  rw [← rawBundleConnLap_trivial_eq_laplacian g hf,
    rawBundleConnLap_eq_sum_hessian_of_contMDiffAt g (CovariantDerivative.trivial I M ℝ)
      (inferInstance : CovariantDerivative.ContMDiffCovariantDerivative
        (CovariantDerivative.trivial I M ℝ) ∞) hσ]
  simp_rw [CovariantDerivative.hessian_trivial_eq_cotangentCov _ hf]
  rfl

end Operator
namespace Curvature
variable [BoundarylessManifold I M]

theorem sum_ricciTensor_smoothOrthoFrame_eq_metricScalarAt
    (g : SmoothRiemannianMetric I M) (x : M) :
    (∑ i : Fin (Module.finrank ℝ E),
      ricciTensor g x (smoothOrthoFrame g x i x) (smoothOrthoFrame g x i x)) =
        metricScalarAt g x := by
  classical
  have hON : ∀ i j, g.inner x (smoothOrthoFrameBasis g x i) (smoothOrthoFrameBasis g x j) =
      if i = j then (1 : ℝ) else 0 := by
    intro i j
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    simp only [smoothOrthoFrameBasis_apply]
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  rw [metricScalarAt_eq_sum_orthonormalBasis g x (smoothOrthoFrameBasis g x) hON]
  apply Finset.sum_congr rfl
  intro i _
  rw [smoothOrthoFrameBasis_apply]
  exact ricciTensor_eq_metricRicciAt g x _ _

end Curvature
end DifferentialGeometry.Geometry
