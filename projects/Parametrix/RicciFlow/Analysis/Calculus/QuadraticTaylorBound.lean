/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # A genuine quadratic Taylor bound from an ordinary second-derivative bound -/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a closed ball inside an open C2 domain, the actual linear Taylor
remainder is bounded quadratically by the actual second derivative. -/
theorem norm_sub_linear_le_of_second_derivative_bound {U : Set E} (hU : IsOpen U)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f U) {x y : E} {r M : ℝ}
    (hr : 0 ≤ r) (hM : 0 ≤ M) (hball : Metric.closedBall x r ⊆ U)
    (hsecond : ∀ z ∈ Metric.closedBall x r, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M)
    (hy : y ∈ Metric.closedBall x r) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ M * r * ‖y - x‖ := by
  have hx : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr
  have hd (z : E) (hz : z ∈ Metric.closedBall x r) : ContDiffAt ℝ 2 f z :=
    hf.contDiffAt (hU.mem_nhds (hball hz))
  have hd' (z : E) (hz : z ∈ Metric.closedBall x r) :
      DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hd z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hb (z : E) (hz : z ∈ Metric.closedBall x r) :
      ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hsecond z hz
  have hgrad (z : E) (hz : z ∈ Metric.closedBall x r) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ M * r := by
    have hh := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le hd' hb hx hz
    have hdist : ‖z - x‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    exact hh.trans (mul_le_mul_of_nonneg_left hdist hM)
  let G := fun z => f z - fderiv ℝ f x z
  have hg (z : E) (hz : z ∈ Metric.closedBall x r) : DifferentiableAt ℝ G z :=
    ((hd z hz).differentiableAt (by norm_num)).sub (fderiv ℝ f x).differentiableAt
  have hgb (z : E) (hz : z ∈ Metric.closedBall x r) : ‖fderiv ℝ G z‖ ≤ M * r := by
    change ‖fderiv ℝ (f - ⇑(fderiv ℝ f x)) z‖ ≤ M * r
    rw [fderiv_sub ((hd z hz).differentiableAt (by norm_num)) (fderiv ℝ f x).differentiableAt,
      (fderiv ℝ f x).fderiv]
    exact hgrad z hz
  have hh := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le hg hgb hx hy
  convert hh using 1
  congr 1
  dsimp only [G]
  rw [map_sub]
  ring

end RicciFlow.Analysis.Calculus
