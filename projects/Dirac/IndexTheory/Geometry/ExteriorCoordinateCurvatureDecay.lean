import IndexTheory.Geometry.ExteriorInverseGramBounds
import IndexTheory.Geometry.MetricCoordinateDecay
import IndexTheory.Geometry.CoordinateCurvatureBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Full coordinate curvature decay from actual exterior C² metric decay -/
set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- Exterior Euclidean coefficient decay through order two produces the full
actual coordinate Riemann decay beyond a single late radius. Only the given
exterior is used, and no derivative of order three is required. -/
theorem exists_late_chartRiemannTensor_decay_of_coefficient_decay
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    {C τ R₀ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ x : U, R₀ ≤ ‖(x : E)‖ →
      ‖iteratedFDeriv ℝ k (fun y => metricCoefficientsOnOpen U g y -
        (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C * ‖(x : E)‖ ^ (-τ - (k : ℝ))) :
    ∃ R₁ D : ℝ, R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧ 0 ≤ D ∧
      ∀ α x : U, R₁ ≤ ‖(x : E)‖ → ∀ i j k l : Fin (Module.finrank ℝ E),
      |chartRiemannTensor g α i j k l x| ≤ D * ‖(x : E)‖ ^ (-τ - 2) := by
  have hzero (x : U) (hx : R₀ ≤ ‖(x : E)‖) :
      ‖metricCoefficientsOnOpen U g x - (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)‖ ≤
        C * ‖(x : E)‖ ^ (-τ) := by
    simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero] using hdecay 0 (by omega) x hx
  obtain ⟨R,A,hR,hA,hinv⟩ := exists_late_inverseGram_bound_of_coefficient_decay U g hτ hzero
  obtain ⟨D,hD,hder⟩ := exists_coordinate_metric_derivative_decay U g
    (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ) hC hdecay
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨max R 1,3*n*A*D+(15/2)*n^3*A^2*D^2,
    hR.trans (le_max_left _ _),le_max_right _ _,by positivity,fun α x hx i j k l => ?_⟩
  have hxR : R ≤ ‖(x : E)‖ := (le_max_left _ _).trans hx
  have hx₀ := hR.trans hxR
  have hx₁ : 1 ≤ ‖(x : E)‖ := (le_max_right _ _).trans hx
  have hbound := chartRiemannTensor_abs_le_of_metric_jet_bounds g α
    (mem_interior_extChartAt_opens_target U α x) hA
    (mul_nonneg hD (Real.rpow_nonneg (norm_nonneg _) _))
    (hinv α x hxR) (hder α x hx₀).1 (hder α x hx₀).2 i j k l
  have hpow : (‖(x : E)‖ ^ (-τ - 1)) ^ 2 ≤ ‖(x : E)‖ ^ (-τ - 2) := by
    rw [← Real.rpow_mul_natCast (norm_nonneg _)]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num; linarith)
  have hquad : (D * ‖(x : E)‖ ^ (-τ - 1)) ^ 2 ≤ D ^ 2 * ‖(x : E)‖ ^ (-τ - 2) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
  calc
    _ ≤ 3*n*A*(D*‖(x : E)‖^(-τ-2))+
        (15/2)*n^3*A^2*(D*‖(x : E)‖^(-τ-1))^2 := hbound
    _ ≤ 3*n*A*(D*‖(x : E)‖^(-τ-2))+
        (15/2)*n^3*A^2*(D^2*‖(x : E)‖^(-τ-2)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hquad
        (by positivity : 0 ≤ (15/2 : ℝ)*n^3*A^2))
    _ = _ := by ring

end IndexTheory
