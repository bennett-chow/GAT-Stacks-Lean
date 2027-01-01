import IndexTheory.Analysis.HodgeStarL2Commutation
import IndexTheory.Analysis.TwoFormHeatKernelTimeRegularity
import IndexTheory.Geometry.TwoFormStarTraceBound
import Mathlib.Tactic.Linter

/-! # Hodge-star compatibility of the actual two-form heat kernel -/
noncomputable section
attribute [local instance] DifferentialGeometry.Geometry.Curvature.twoFormFiniteDimensional
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology InnerProductSpace

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

/-- The smooth realization of the completed heat semigroup preserves Hodge star. -/
theorem smoothTwoFormHeatSemigroup_hodgeStar (t : ℝ) (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) :
    smoothTwoFormHeatSemigroup g o t ht (metricHodgeStarTwoFormL2 g o f) =
      metricHodgeStarTwoForm g o (smoothTwoFormHeatSemigroup g o t ht f) := by
  apply smoothFormToAlternatingL2_injective g 2
  rw [smoothTwoFormHeatSemigroup_toL2, ← metricHodgeStarTwoFormL2_smoothForm,
    smoothTwoFormHeatSemigroup_toL2]
  exact congrArg (fun A => A f) (twoFormHeatSemigroup_commute_hodgeStar g o ht.le).eq

/-- Heat evaluation intertwines the completed and fibrewise Hodge stars. -/
theorem twoFormHeatEvaluation_hodgeStar (t : ℝ) (ht : 0 < t) (x : M)
    (f : (tensorL2AlternatingProjection g 2).range) :
    twoFormHeatEvaluation g o t ht x (metricHodgeStarTwoFormL2 g o f) =
      metricHodgeStarTwoFormEndomorphism g o x (twoFormHeatEvaluation g o t ht x f) := by
  simp only [twoFormHeatEvaluation_apply, smoothTwoFormHeatSemigroup_hodgeStar,
    metricHodgeStarTwoFormEndomorphism_apply_section]

omit [CompactSpace M] [I.Boundaryless] in
private theorem star_twice (x : M) (v : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    metricHodgeStarTwoFormEndomorphism g o x (metricHodgeStarTwoFormEndomorphism g o x v) = v := by
  let : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
      (Module.finBasis ℝ E)).finiteDimensional_of_finite
  obtain ⟨α, hα⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := E [⋀^Fin 2]→L[ℝ] ℝ) (V := fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (n := (⊤ : ℕ∞)) x v
  rw [← hα, metricHodgeStarTwoFormEndomorphism_apply_section,
    metricHodgeStarTwoFormEndomorphism_apply_section, metricHodgeStarTwoForm_apply_twice]

omit [CompactSpace M] [I.Boundaryless] in
private theorem inner_star_left (x : M) (a b : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner (metricHodgeStarTwoFormEndomorphism g o x a) b =
      (twoFormMetricData g x).inner a (metricHodgeStarTwoFormEndomorphism g o x b) := by
  have hi := twoFormMetricData_inner_hodgeStarTwoFormEndomorphism g o x a
    (metricHodgeStarTwoFormEndomorphism g o x b)
  rw [star_twice] at hi
  exact hi

/-- The adjoint heat evaluation intertwines fibrewise and completed Hodge star. -/
theorem twoFormHeatEvaluationAdjoint_hodgeStar (t : ℝ) (ht : 0 < t) (x : M)
    (v : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormHeatEvaluationAdjoint g o t ht x (metricHodgeStarTwoFormEndomorphism g o x v) =
      metricHodgeStarTwoFormL2 g o (twoFormHeatEvaluationAdjoint g o t ht x v) := by
  apply ext_inner_right ℝ
  intro f
  have hs := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (metricHodgeStarTwoFormL2_isSelfAdjoint g o))
      (twoFormHeatEvaluationAdjoint g o t ht x v) f
  change ⟪metricHodgeStarTwoFormL2 g o (twoFormHeatEvaluationAdjoint g o t ht x v), f⟫_ℝ =
    ⟪twoFormHeatEvaluationAdjoint g o t ht x v, metricHodgeStarTwoFormL2 g o f⟫_ℝ at hs
  rw [hs, twoFormHeatEvaluationAdjoint_inner, twoFormHeatEvaluationAdjoint_inner,
    twoFormHeatEvaluation_hodgeStar, inner_star_left]

/-- The actual heat kernel intertwines Hodge star at its two base points. -/
theorem twoFormHeatKernel_hodgeStar (t : ℝ) (ht : 0 < t) (x y : M)
    (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormHeatKernel g o t ht x y (metricHodgeStarTwoFormEndomorphism g o y v) =
      metricHodgeStarTwoFormEndomorphism g o x (twoFormHeatKernel g o t ht x y v) := by
  simp only [twoFormHeatKernel, ContinuousLinearMap.comp_apply,
    twoFormHeatEvaluationAdjoint_hodgeStar, twoFormHeatEvaluation_hodgeStar]

end IndexTheory.Analysis
