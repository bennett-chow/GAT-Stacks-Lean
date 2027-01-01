import IndexTheory.Analysis.SmoothFormAlternatingL2Density
import IndexTheory.Analysis.MetricHodgeStarL2
import IndexTheory.Analysis.TwoFormHeatSemigroupEigenforms
import IndexTheory.Hodge.SmoothHodgeGreenStar

/-! # Hodge star commutes with the completed resolvent, Green and heat operators -/
noncomputable section
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]

private theorem resolvent_star_smooth (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α : DifferentialForm I M 2) :
    twoFormCurvatureShiftedResolvent g (metricHodgeStarTwoFormL2 g o
      (smoothFormToAlternatingL2 g 2 α)) =
    metricHodgeStarTwoFormL2 g o (twoFormCurvatureShiftedResolvent g
      (smoothFormToAlternatingL2 g 2 α)) := by
  obtain ⟨β, hβ⟩ := exists_smooth_twoFormCurvatureShiftedResolvent g α
  have heq : metricHodgeLaplacianTwoForm g o β +
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • β = α := by
    apply smoothFormToAlternatingL2_injective g 2
    apply twoFormCurvatureShiftedResolvent_injective g
    exact (twoFormCurvatureShiftedResolvent_smoothForm g o β).trans hβ
  have hs := twoFormCurvatureShiftedResolvent_smoothForm g o (metricHodgeStarTwoForm g o β)
  rw [metricHodgeLaplacianTwoForm_hodgeStar, ← map_smul, ← map_add, heq] at hs
  rw [metricHodgeStarTwoFormL2_smoothForm, ← hβ, metricHodgeStarTwoFormL2_smoothForm]
  exact hs

/-- The actual completed metric star commutes with the shifted Hodge resolvent. -/
theorem twoFormCurvatureShiftedResolvent_commute_hodgeStar
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    Commute (twoFormCurvatureShiftedResolvent g)
      (metricHodgeStarTwoFormL2 g o).toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ContinuousLinearMap.coeFn_injective
  exact (smoothFormToAlternatingL2_denseRange g 2).equalizer
    ((twoFormCurvatureShiftedResolvent g).continuous.comp (metricHodgeStarTwoFormL2 g o).continuous)
    ((metricHodgeStarTwoFormL2 g o).continuous.comp (twoFormCurvatureShiftedResolvent g).continuous)
    (funext (resolvent_star_smooth g o))

/-- The canonical completed kernel projection commutes with metric star. -/
theorem twoFormCurvatureKernelProjection_commute_hodgeStar
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    Commute (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection
      (metricHodgeStarTwoFormL2 g o).toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ContinuousLinearMap.coeFn_injective
  apply (smoothFormToAlternatingL2_denseRange g 2).equalizer
    ((eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection.continuous.comp
        (metricHodgeStarTwoFormL2 g o).continuous)
    ((metricHodgeStarTwoFormL2 g o).continuous.comp
      (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection.continuous)
  funext α
  change (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection
      (metricHodgeStarTwoFormL2 g o (smoothFormToAlternatingL2 g 2 α)) =
    metricHodgeStarTwoFormL2 g o ((eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection
      (smoothFormToAlternatingL2 g 2 α))
  rw [metricHodgeStarTwoFormL2_smoothForm, ← smoothTwoFormCurvatureKernelProjection_toL2,
    ← smoothTwoFormCurvatureKernelProjection_toL2, metricHodgeStarTwoFormL2_smoothForm,
    smoothTwoFormCurvatureKernelProjection_hodgeStar]

/-- The actual bounded Green operator commutes with completed metric star. -/
theorem twoFormCurvatureGreen_commute_hodgeStar
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    Commute (twoFormCurvatureGreen g)
      (metricHodgeStarTwoFormL2 g o).toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ContinuousLinearMap.coeFn_injective
  apply (smoothFormToAlternatingL2_denseRange g 2).equalizer
    ((twoFormCurvatureGreen g).continuous.comp (metricHodgeStarTwoFormL2 g o).continuous)
    ((metricHodgeStarTwoFormL2 g o).continuous.comp (twoFormCurvatureGreen g).continuous)
  funext α
  change twoFormCurvatureGreen g (metricHodgeStarTwoFormL2 g o
      (smoothFormToAlternatingL2 g 2 α)) =
    metricHodgeStarTwoFormL2 g o (twoFormCurvatureGreen g (smoothFormToAlternatingL2 g 2 α))
  rw [metricHodgeStarTwoFormL2_smoothForm, ← smoothTwoFormCurvatureGreen_toL2,
    ← smoothTwoFormCurvatureGreen_toL2, metricHodgeStarTwoFormL2_smoothForm,
    smoothTwoFormCurvatureGreen_hodgeStar]

/-- At every nonnegative time, the actual heat semigroup commutes with completed metric star. -/
theorem twoFormHeatSemigroup_commute_hodgeStar
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 ≤ t) :
    Commute (twoFormHeatSemigroup g o t)
      (metricHodgeStarTwoFormL2 g o).toContinuousLinearEquiv.toContinuousLinearMap := by
  let b := twoFormCurvatureShiftedResolventEigenbasis g
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
  rintro _ ⟨i, rfl⟩
  change twoFormHeatSemigroup g o t (metricHodgeStarTwoFormL2 g o (b i)) =
    metricHodgeStarTwoFormL2 g o (twoFormHeatSemigroup g o t (b i))
  have he : twoFormCurvatureShiftedResolvent g (metricHodgeStarTwoFormL2 g o (b i)) =
      (i.1 : ℝ) • metricHodgeStarTwoFormL2 g o (b i) := by
    have hc := congrArg (fun T => T (b i))
      (twoFormCurvatureShiftedResolvent_commute_hodgeStar g o).eq
    change twoFormCurvatureShiftedResolvent g (metricHodgeStarTwoFormL2 g o (b i)) =
      metricHodgeStarTwoFormL2 g o (twoFormCurvatureShiftedResolvent g (b i)) at hc
    rw [hc, twoFormCurvatureShiftedResolventEigenbasis_apply, map_smul]
  rw [twoFormHeatSemigroup_apply_of_resolvent_eigenvector g o ht _ he,
    twoFormHeatSemigroup_apply_basis g o ht, map_smul]

end IndexTheory.Analysis
