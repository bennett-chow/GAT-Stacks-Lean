import IndexTheory.Analysis.TwoFormHeatSemigroup
import IndexTheory.Analysis.HilbertBasisDiagonalOperator

/-! # Positivity and injectivity of the actual two-form heat semigroup -/
noncomputable section
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff RealInnerProductSpace

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]

/-- At nonnegative time the actual spectral two-form heat operator is self-adjoint. -/
theorem twoFormHeatSemigroup_isSelfAdjoint
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 ≤ t) : IsSelfAdjoint (twoFormHeatSemigroup g o t) := by
  exact (twoFormCurvatureShiftedResolventEigenbasis g).isSelfAdjoint_of_repr_apply
    (twoFormHeatSemigroup g o t)
    (fun i => Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t))
    (fun f i => twoFormHeatSemigroup_repr_apply g o ht f i)

/-- The actual two-form heat operator has a nonnegative quadratic form. -/
theorem twoFormHeatSemigroup_inner_nonneg
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 ≤ t) (f : (tensorL2AlternatingProjection g 2).range) :
    0 ≤ ⟪f, twoFormHeatSemigroup g o t f⟫ := by
  exact (twoFormCurvatureShiftedResolventEigenbasis g).inner_nonneg_of_repr_apply
    (twoFormHeatSemigroup g o t)
    (fun i => Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t))
    (fun u i => twoFormHeatSemigroup_repr_apply g o ht u i)
    (fun _ => (Real.exp_pos _).le) f

/-- No nonzero alternating L² form is annihilated in finite nonnegative heat time. -/
theorem twoFormHeatSemigroup_injective
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 ≤ t) : Function.Injective (twoFormHeatSemigroup g o t) := by
  exact (twoFormCurvatureShiftedResolventEigenbasis g).injective_of_repr_apply
    (twoFormHeatSemigroup g o t)
    (fun i => Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t))
    (fun f i => twoFormHeatSemigroup_repr_apply g o ht f i)
    (fun _ => ne_of_gt (Real.exp_pos _))

end IndexTheory.Analysis
