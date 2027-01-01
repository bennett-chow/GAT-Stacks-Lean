import IndexTheory.Geometry.MetricCoefficientDecay
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Ellipticity from Euclidean metric coefficient control -/
set_option autoImplicit false
noncomputable section
open Set TopologicalSpace DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Operator-norm distance from the Euclidean bilinear form controls both
quadratic-form inequalities, with the same perturbation size. -/
theorem quadratic_bounds_of_norm_sub_inner_le
    (B : E →L[ℝ] E →L[ℝ] ℝ) {δ : ℝ} (h : ‖B - (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)‖ ≤ δ) (v : E) :
    (1 - δ) * ‖v‖ ^ 2 ≤ B v v ∧ B v v ≤ (1 + δ) * ‖v‖ ^ 2 := by
  have hb := (B - (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)).le_opNorm₂ v v
  change ‖B v v - inner ℝ v v‖ ≤ _ at hb
  rw [Real.norm_eq_abs,real_inner_self_eq_norm_sq] at hb
  have hmul : ‖B - (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)‖ * ‖v‖ * ‖v‖ ≤ δ * ‖v‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖v‖)]
  have hbound := abs_le.mp (hb.trans hmul)
  constructor <;> nlinarith

/-- In particular a coefficient perturbation of at most one half gives the
standard uniform comparison with the Euclidean metric. -/
theorem metric_inner_bounds_of_coefficient_norm_le_half
    (U : Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) (x : U)
    (h : ‖metricCoefficientsOnOpen U g x - (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)‖ ≤ 1 / 2) (v : E) :
    (1 / 2) * ‖v‖ ^ 2 ≤ g.inner x v v ∧ g.inner x v v ≤ 2 * ‖v‖ ^ 2 := by
  have hb := quadratic_bounds_of_norm_sub_inner_le (metricCoefficientsOnOpen U g x) h v
  have heval : metricCoefficientsOnOpen U g x v v = g.inner x v v :=
    congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ => B v v) (metricCoefficientsOnOpen_apply U g x)
  constructor
  · calc
      (1 / 2) * ‖v‖ ^ 2 = (1 - 1 / 2) * ‖v‖ ^ 2 := by ring
      _ ≤ metricCoefficientsOnOpen U g x v v := hb.1
      _ = g.inner x v v := heval
  · calc
      g.inner x v v = metricCoefficientsOnOpen U g x v v := heval.symm
      _ ≤ (1 + 1 / 2) * ‖v‖ ^ 2 := hb.2
      _ ≤ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

end IndexTheory
