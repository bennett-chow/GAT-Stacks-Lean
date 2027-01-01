import IndexTheory.Hodge.SmoothHodgeGreenTwoForm

/-! # The canonical smooth Hodge decomposition in degree two -/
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

/-- Every smooth two-form is the sum of its canonical harmonic, exact and
coexact components, with both potentials given by the same Green form. -/
theorem smooth_twoForm_hodge_decomposition
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    α = smoothTwoFormCurvatureKernelProjection g α +
      exteriorDerivative (metricCodifferentialTwoForm g o (smoothTwoFormCurvatureGreen g α)) +
      metricCodifferentialThreeForm g o (exteriorDerivative (smoothTwoFormCurvatureGreen g α)) := by
  have h := metricHodgeLaplacianTwoForm_smoothGreen g o α
  rw [metricHodgeLaplacianTwoForm_apply] at h
  calc
    α = _ + smoothTwoFormCurvatureKernelProjection g α :=
      (eq_sub_iff_add_eq.mp h).symm
    _ = _ := by abel

/-- The actual smooth kernel projection fixes every harmonic two-form. -/
theorem smoothTwoFormCurvatureKernelProjection_eq_self_of_harmonic
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (hα : metricHodgeLaplacianTwoForm g o α = 0) :
    smoothTwoFormCurvatureKernelProjection g α = α := by
  have h := smoothTwoFormCurvatureGreen_hodgeLaplacian g o α
  rw [hα, map_zero] at h
  exact (sub_eq_zero.mp h.symm).symm

/-- The residual of the canonical smooth kernel projection is orthogonal to
all harmonic forms for the geometric exterior L² pairing. -/
theorem smoothTwoFormCurvatureKernelProjection_residual_orthogonal
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α β : DifferentialForm I M 2) (hβ : metricHodgeLaplacianTwoForm g o β = 0) :
    metricFormL2Inner g (α - smoothTwoFormCurvatureKernelProjection g α) β = 0 := by
  rw [← metricHodgeLaplacianTwoForm_smoothGreen g o α,
    metricHodgeLaplacianTwoForm_symmetric, hβ, metricFormL2Inner_zero_right]

/-- The harmonic component of an exact two-form vanishes. -/
theorem smoothTwoFormCurvatureKernelProjection_exteriorDerivative
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) :
    smoothTwoFormCurvatureKernelProjection g (exteriorDerivative α) = 0 := by
  let h := smoothTwoFormCurvatureKernelProjection g (exteriorDerivative α)
  have hh : metricHodgeLaplacianTwoForm g o h = 0 :=
    metricHodgeLaplacianTwoForm_smoothProjection g o (exteriorDerivative α)
  have hp := smoothTwoFormCurvatureKernelProjection_residual_orthogonal g o
    (exteriorDerivative α) h hh
  have hδ := ((metricHodgeLaplacianTwoForm_eq_zero_iff g o h).mp hh).2
  rw [sub_eq_add_neg, ← neg_one_smul ℝ h, metricFormL2Inner_add_left,
    metricFormL2Inner_smul_left, neg_one_mul, ← sub_eq_add_neg,
    metricCodifferentialTwoForm_formalAdjoint,
    hδ, metricFormL2Inner_zero_right, zero_sub, neg_eq_zero] at hp
  exact (metricFormL2Inner_self_eq_zero g h).mp hp

/-- The harmonic component of a coexact two-form vanishes. -/
theorem smoothTwoFormCurvatureKernelProjection_codifferential
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 3) :
    smoothTwoFormCurvatureKernelProjection g (metricCodifferentialThreeForm g o α) = 0 := by
  let h := smoothTwoFormCurvatureKernelProjection g (metricCodifferentialThreeForm g o α)
  have hh : metricHodgeLaplacianTwoForm g o h = 0 :=
    metricHodgeLaplacianTwoForm_smoothProjection g o (metricCodifferentialThreeForm g o α)
  have hp := smoothTwoFormCurvatureKernelProjection_residual_orthogonal g o
    (metricCodifferentialThreeForm g o α) h hh
  have hd := ((metricHodgeLaplacianTwoForm_eq_zero_iff g o h).mp hh).1
  rw [sub_eq_add_neg, ← neg_one_smul ℝ h, metricFormL2Inner_add_left,
    metricFormL2Inner_smul_left, neg_one_mul, ← sub_eq_add_neg,
    metricFormL2Inner_symm g
      (metricCodifferentialThreeForm g o α) h,
    ← metricCodifferentialThreeForm_formalAdjoint, hd,
    metricFormL2Inner_zero_left, zero_sub, neg_eq_zero] at hp
  exact (metricFormL2Inner_self_eq_zero g h).mp hp

end IndexTheory
