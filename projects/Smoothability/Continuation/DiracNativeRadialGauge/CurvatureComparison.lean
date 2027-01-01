import Continuation.DeterminantCurvature.Curvature.Sections
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor

/-! Equality of the original intrinsic curvature and the canonical connection tensor. -/
noncomputable section
open Bundle FiberBundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- The original intrinsic curvature operator agrees with the independently bundled
curvature tensor of the same connection, with the same ordered-pair convention. -/
theorem riemannOp_eq_curvatureTensor (x : M) (u v : TangentSpace I x) (z : V x) :
    riemannOp cov x u v z = cov.curvatureTensor x u v z := by
  have h := cov.curvatureTensor_apply x
    (smoothExtensionTangent_contMDiff x u) (smoothExtensionTangent_contMDiff x v)
    (smoothExtensionFiber_contMDiff x z)
  rw [smoothExtensionTangent_eq, smoothExtensionTangent_eq, smoothExtensionFiber_eq] at h
  change riemannSec cov (smoothExtensionTangent x u) (smoothExtensionTangent x v)
    (smoothExtensionFiber x z) x = _
  exact h.symm

end DifferentialGeometry.Geometry.Curvature
