import IndexTheory.Analysis.HodgeStarL2Commutation
import IndexTheory.Analysis.HodgeLaplacianTwoFormL2

/-! # Hodge star preserves the actual unbounded Hodge domain and action -/
noncomputable section
open Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]

private theorem star_mem_domain (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {u : (tensorL2AlternatingProjection g 2).range}
    (hu : u ∈ (hodgeLaplacianTwoFormL2 g).domain) :
    metricHodgeStarTwoFormL2 g o u ∈ (hodgeLaplacianTwoFormL2 g).domain := by
  rw [hodgeLaplacianTwoFormL2_domain] at hu ⊢
  obtain ⟨v, rfl⟩ := hu
  refine ⟨metricHodgeStarTwoFormL2 g o v, ?_⟩
  exact congrArg (fun T => T v) (twoFormCurvatureShiftedResolvent_commute_hodgeStar g o).eq

/-- The actual Hodge operator domain is invariant under the completed star involution. -/
theorem metricHodgeStarTwoFormL2_mem_hodgeLaplacianTwoFormL2_domain_iff
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (u : (tensorL2AlternatingProjection g 2).range) :
    metricHodgeStarTwoFormL2 g o u ∈ (hodgeLaplacianTwoFormL2 g).domain ↔
      u ∈ (hodgeLaplacianTwoFormL2 g).domain := by
  constructor
  · intro h
    simpa only [metricHodgeStarTwoFormL2_apply_twice] using star_mem_domain g o h
  · exact star_mem_domain g o

/-- Completed Hodge star commutes with the genuine Hodge realization on its domain. -/
theorem hodgeLaplacianTwoFormL2_hodgeStar
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (u : (hodgeLaplacianTwoFormL2 g).domain) :
    hodgeLaplacianTwoFormL2 g
        ⟨metricHodgeStarTwoFormL2 g o u,
          (metricHodgeStarTwoFormL2_mem_hodgeLaplacianTwoFormL2_domain_iff g o u).mpr u.property⟩ =
      metricHodgeStarTwoFormL2 g o (hodgeLaplacianTwoFormL2 g u) := by
  let v : (hodgeLaplacianTwoFormL2 g).domain :=
    ⟨metricHodgeStarTwoFormL2 g o u,
      (metricHodgeStarTwoFormL2_mem_hodgeLaplacianTwoFormL2_domain_iff g o u).mpr u.property⟩
  change hodgeLaplacianTwoFormL2 g v = metricHodgeStarTwoFormL2 g o (hodgeLaplacianTwoFormL2 g u)
  apply add_right_cancel (b := (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
    metricHodgeStarTwoFormL2 g o (u : (tensorL2AlternatingProjection g 2).range))
  apply twoFormCurvatureShiftedResolvent_injective g
  calc
    _ = metricHodgeStarTwoFormL2 g o (u : (tensorL2AlternatingProjection g 2).range) :=
      twoFormCurvatureShiftedResolvent_hodgeLaplacianTwoFormL2 g v
    _ = metricHodgeStarTwoFormL2 g o (twoFormCurvatureShiftedResolvent g
        (hodgeLaplacianTwoFormL2 g u + (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
          (u : (tensorL2AlternatingProjection g 2).range))) :=
      congrArg (metricHodgeStarTwoFormL2 g o)
        (twoFormCurvatureShiftedResolvent_hodgeLaplacianTwoFormL2 g u).symm
    _ = twoFormCurvatureShiftedResolvent g (metricHodgeStarTwoFormL2 g o
        (hodgeLaplacianTwoFormL2 g u + (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
          (u : (tensorL2AlternatingProjection g 2).range))) :=
      (congrArg (fun T => T (hodgeLaplacianTwoFormL2 g u +
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
          (u : (tensorL2AlternatingProjection g 2).range)))
        (twoFormCurvatureShiftedResolvent_commute_hodgeStar g o).eq).symm
    _ = _ := by rw [map_add, map_smul]

end IndexTheory.Analysis
