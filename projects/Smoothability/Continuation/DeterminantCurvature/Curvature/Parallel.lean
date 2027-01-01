import Continuation.DeterminantCurvature.Curvature.Sections

/-! # The actual curvature operator annihilates a smooth parallel section -/

noncomputable section
open Bundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Vanishing follows from the genuine covariant derivative of a smooth section. -/
theorem riemannOp_apply_eq_zero_of_parallel
    (cov : CovariantDerivative I F V) [cov.ContMDiffCovariantDerivative ∞]
    {s : ∀ x, V x} (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% s))
    (hparallel : ∀ x, cov s x = 0) (x : M) (v w : TangentSpace I x) :
    riemannOp cov x v w (s x) = 0 := by
  have hc (X : ∀ y, TangentSpace I y) : covApply cov X s = 0 := by
    funext y
    simp only [covApply, hparallel y, zero_apply, Pi.zero_apply]
  rw [riemannOp_apply_fun,
    riemannOpFun_well_defined (smoothExtensionTangent_contMDiff x v)
      (smoothExtensionTangent_contMDiff x w) hs
      (smoothExtensionTangent_eq x v) (smoothExtensionTangent_eq x w) rfl]
  simp only [riemannSec, hc, CovariantDerivative.zero, Pi.zero_apply, zero_apply,
    hparallel, sub_zero]

end DifferentialGeometry.Geometry.Curvature
