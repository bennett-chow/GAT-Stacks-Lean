import IndexTheory.Analysis.SmoothFormL2Pairing
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Inner
import Mathlib.Tactic.Linter

/-! # Pointwise tensor normalization of differential forms -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff BigOperators RealInnerProductSpace InnerProductSpace

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The canonical alternating inclusion has the degree-factorial tensor normalization. -/
theorem riemannianFiberNormSq_smoothFormToTensor {k : ℕ}
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M k) (x : M) :
    riemannianFiberNormSq g 0 k x ((smoothFormToTensor g α).toSection x) =
      (k.factorial : ℝ) * metricExteriorInnerAt g x (α x) (α x) := by
  have heval : (smoothFormToTensor g α).toSection x
      (unitZeroSec (I := I) (M := M) x) = (α x).toContinuousMultilinearMap := by
    ext v
    change (MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (unitZeroSec (I := I) (M := M) x)) • (α x) v = (α x) v
    change (1 : ℝ) • (α x) v = (α x) v
    exact one_smul _ _
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise,
    tensorInnerPointwise_eq_inner0S, heval]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x k b
    (metricInverseInBasis_of_orthonormal g b hb)]
  exact (factorial_mul_metricExteriorInnerAt g x b hb (α x) (α x)).symm

end IndexTheory.Analysis
