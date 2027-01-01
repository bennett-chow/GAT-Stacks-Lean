import IndexTheory.Analysis.TwoFormHeatEquation
import IndexTheory.Analysis.TwoFormHeatSemigroupPositivity

/-! # Compactness and dense range of the actual two-form heat operator -/
noncomputable section
open Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]

/-- At positive time the actual Hodge heat operator is compact. -/
theorem twoFormHeatSemigroup_isCompactOperator
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 < t) : IsCompactOperator (twoFormHeatSemigroup g o t) := by
  let B := (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
    twoFormHeatSemigroup g o t - twoFormHeatSemigroupDeriv g o t ht
  have hfactor : (twoFormCurvatureShiftedResolvent g).comp B =
      twoFormHeatSemigroup g o t := by
    apply ContinuousLinearMap.ext
    intro f
    have h := twoFormCurvatureShiftedResolvent_hodgeLaplacianTwoFormL2 g
      ⟨twoFormHeatSemigroup g o t f,
        twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain g o ht f⟩
    rw [hodgeLaplacianTwoFormL2_heatSemigroup] at h
    change twoFormCurvatureShiftedResolvent g
      ((‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • twoFormHeatSemigroup g o t f -
        twoFormHeatSemigroupDeriv g o t ht f) = twoFormHeatSemigroup g o t f
    rw [sub_eq_add_neg, add_comm]
    exact h
  rw [← hfactor]
  exact (twoFormCurvatureShiftedResolvent_isCompactOperator g).comp_clm B

/-- No L² direction is orthogonal to the heat range at a finite nonnegative time. -/
theorem twoFormHeatSemigroup_denseRange
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 ≤ t) : DenseRange (twoFormHeatSemigroup g o t) := by
  change Dense ((twoFormHeatSemigroup g o t).range :
    Set (tensorL2AlternatingProjection g 2).range)
  have hs : (twoFormHeatSemigroup g o t).IsSymmetric :=
    (twoFormHeatSemigroup_isSelfAdjoint g o ht).isSymmetric
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, hs.orthogonal_range]
  exact LinearMap.ker_eq_bot.mpr (twoFormHeatSemigroup_injective g o ht)

end IndexTheory.Analysis
