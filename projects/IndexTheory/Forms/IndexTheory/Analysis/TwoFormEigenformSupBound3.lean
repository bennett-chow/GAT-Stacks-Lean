import IndexTheory.Analysis.TwoFormHeatKernel3

/-!
# Sup bounds for two-form eigenforms on closed three-manifolds

The heat flow of a two-form Hodge eigenform is `e^{-νt}` times it, and for each `t > 0` one constant
bounds `|α(x)|² ≤ C² e^{2νt} ‖α‖²_{L²}` for every eigenform and every point.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

namespace IndexTheory

/-! ### Sup bounds for two-form eigenforms on a closed three-manifold (APS step A2.4(iii))

An `L²`-normalized two-form eigenform `Δ₂ α = ν α` satisfies `|α(x)|² ≤ C_t² e^{2νt} ‖α‖²_{L²}` for
every `t > 0`, uniformly in `x` and in the eigenform: write `α = e^{νt} P_t α` and use the uniform
evaluation bound of the heat flow `P_t`. -/

namespace Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
  (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)

/-- The smooth heat flow of a two-form eigenform is `e^{-νt}` times the eigenform. -/
theorem smoothTwoFormHeatSemigroup_eigenform3 {t : ℝ} (ht : 0 < t) {ν : ℝ}
    (α : DifferentialForm I M 2) (hα : metricHodgeLaplacian3Two g o α = ν • α) :
    smoothTwoFormHeatSemigroup3 g o t ht (smoothFormToAlternatingL2 g 2 α) =
      Real.exp (-ν * t) • α := by
  apply smoothFormToAlternatingL2_injective g 2
  rw [smoothTwoFormHeatSemigroup_toL23, twoFormHeatSemigroup_apply_smooth_eigenform3 g o ht.le α hα,
    map_smul]

/-- **Uniform sup bound for two-form eigenforms**: for every `t > 0` there is `C` with
`|α(x)|² ≤ C² e^{2νt} ‖α‖²` for all eigenforms `Δ₂ α = ν α` and all points `x`. -/
theorem exists_twoFormEigenform_sup_bound3 (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : ℝ) (α : DifferentialForm I M 2),
      metricHodgeLaplacian3Two g o α = ν • α → ∀ x : M,
        metricExteriorInnerAt g x (α x) (α x) ≤
          C ^ 2 * Real.exp (2 * ν * t) * ‖smoothFormToAlternatingL2 g 2 α‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_twoFormHeat_evaluation_bound3 g o t ht
  refine ⟨C, hC, fun ν α hα x => ?_⟩
  have h := hbound (smoothFormToAlternatingL2 g 2 α) x
  rw [smoothTwoFormHeatSemigroup_eigenform3 g o ht α hα, DifferentialForm.smul_apply,
    metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm, metricExteriorInnerAt_smul_left]
    at h
  have he : Real.exp (-ν * t) * Real.exp (-ν * t) * Real.exp (2 * ν * t) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hpos : 0 ≤ Real.exp (2 * ν * t) := (Real.exp_pos _).le
  calc metricExteriorInnerAt g x (α x) (α x)
      = (Real.exp (-ν * t) * (Real.exp (-ν * t) * metricExteriorInnerAt g x (α x) (α x))) *
          Real.exp (2 * ν * t) := by
        rw [← mul_assoc, mul_right_comm, he, one_mul]
    _ ≤ (C ^ 2 * ‖smoothFormToAlternatingL2 g 2 α‖ ^ 2) * Real.exp (2 * ν * t) :=
        mul_le_mul_of_nonneg_right h hpos
    _ = C ^ 2 * Real.exp (2 * ν * t) * ‖smoothFormToAlternatingL2 g 2 α‖ ^ 2 := by ring

end Analysis

end IndexTheory
