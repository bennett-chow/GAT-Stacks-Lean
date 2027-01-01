import IndexTheory.Hodge.SmoothHodgeDecompositionTwoForm

/-! # Hodge star commutes with the canonical smooth Green and kernel maps -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open IndexTheory.Analysis
open scoped Manifold ContDiff

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]

omit [I.Boundaryless] in
private theorem star_pairing (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α β : DifferentialForm I M 2) :
    metricFormL2Inner g (metricHodgeStarTwoForm g o α) β =
      metricFormL2Inner g α (metricHodgeStarTwoForm g o β) := by
  simpa only [metricHodgeStarTwoForm_apply_twice] using
    metricFormL2Inner_hodgeStarTwoForm g o α (metricHodgeStarTwoForm g o β)

private theorem projection_pairing (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α β : DifferentialForm I M 2)
    (hβ : metricHodgeLaplacianTwoForm g o β = 0) :
    metricFormL2Inner g (smoothTwoFormCurvatureKernelProjection g α) β =
      metricFormL2Inner g α β := by
  have h := smoothTwoFormCurvatureKernelProjection_residual_orthogonal g o α β hβ
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (smoothTwoFormCurvatureKernelProjection g α),
    metricFormL2Inner_add_left, metricFormL2Inner_smul_left, neg_one_mul] at h
  linarith

/-- Hodge star commutes with the canonical smooth harmonic projection. -/
theorem smoothTwoFormCurvatureKernelProjection_hodgeStar
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    smoothTwoFormCurvatureKernelProjection g (metricHodgeStarTwoForm g o α) =
      metricHodgeStarTwoForm g o (smoothTwoFormCurvatureKernelProjection g α) := by
  let u := smoothTwoFormCurvatureKernelProjection g (metricHodgeStarTwoForm g o α)
  let v := metricHodgeStarTwoForm g o (smoothTwoFormCurvatureKernelProjection g α)
  have hu : metricHodgeLaplacianTwoForm g o u = 0 :=
    metricHodgeLaplacianTwoForm_smoothProjection g o _
  have hv : metricHodgeLaplacianTwoForm g o v = 0 := by
    rw [metricHodgeLaplacianTwoForm_hodgeStar,
      metricHodgeLaplacianTwoForm_smoothProjection, map_zero]
  have hw : metricHodgeLaplacianTwoForm g o (u - v) = 0 := by
    rw [map_sub, hu, hv, sub_self]
  have hsw : metricHodgeLaplacianTwoForm g o (metricHodgeStarTwoForm g o (u - v)) = 0 := by
    rw [metricHodgeLaplacianTwoForm_hodgeStar, hw, map_zero]
  have hp : metricFormL2Inner g u (u - v) = metricFormL2Inner g v (u - v) := by
    change metricFormL2Inner g (smoothTwoFormCurvatureKernelProjection g
      (metricHodgeStarTwoForm g o α)) (u - v) = _
    rw [projection_pairing g o _ _ hw]
    change _ = metricFormL2Inner g (metricHodgeStarTwoForm g o
      (smoothTwoFormCurvatureKernelProjection g α)) (u - v)
    rw [star_pairing, star_pairing, projection_pairing g o _ _ hsw]
  have hn : metricFormL2Inner g (u - v) (u - v) = 0 := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ v, metricFormL2Inner_add_left,
      metricFormL2Inner_smul_left, neg_one_mul]
    exact sub_eq_zero.mpr hp
  exact sub_eq_zero.mp ((metricFormL2Inner_self_eq_zero g _).mp hn)

/-- Hodge star commutes with the canonical smooth Green operator. -/
theorem smoothTwoFormCurvatureGreen_hodgeStar
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    smoothTwoFormCurvatureGreen g (metricHodgeStarTwoForm g o α) =
      metricHodgeStarTwoForm g o (smoothTwoFormCurvatureGreen g α) := by
  let u := smoothTwoFormCurvatureGreen g (metricHodgeStarTwoForm g o α)
  let v := metricHodgeStarTwoForm g o (smoothTwoFormCurvatureGreen g α)
  have hw : metricHodgeLaplacianTwoForm g o (u - v) = 0 := by
    dsimp [u, v]
    rw [map_sub, metricHodgeLaplacianTwoForm_smoothGreen,
      metricHodgeLaplacianTwoForm_hodgeStar, metricHodgeLaplacianTwoForm_smoothGreen,
      map_sub, smoothTwoFormCurvatureKernelProjection_hodgeStar, sub_self]
  have hp : smoothTwoFormCurvatureKernelProjection g (u - v) = 0 := by
    dsimp [u, v]
    rw [map_sub, smoothTwoFormCurvatureKernelProjection_green,
      smoothTwoFormCurvatureKernelProjection_hodgeStar,
      smoothTwoFormCurvatureKernelProjection_green, map_zero, sub_self]
  rw [smoothTwoFormCurvatureKernelProjection_eq_self_of_harmonic g o (u - v) hw] at hp
  exact sub_eq_zero.mp hp

end IndexTheory
