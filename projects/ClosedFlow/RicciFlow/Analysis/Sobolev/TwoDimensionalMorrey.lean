/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Morrey.SmoothHolderBound

/-! # Physical-scale two-dimensional fourth-gradient oscillation

The constant precedes the center, physical radius and smooth function. The
explicit local Morrey bound is used twice with the SAME ball average, so no
rescaling of the function or measure is hidden. This is the Euclidean analytic
step; producing uniformly controlled intrinsic slice charts is separate.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.EuclideanMorrey

/-- A fixed two-dimensional, exponent-four Morrey constant. -/
def twoDimensionalFourthMorreyConstant : ℝ := 2 * smoothHolderConst 2 4

theorem twoDimensionalFourthMorreyConstant_nonneg : 0 ≤ twoDimensionalFourthMorreyConstant :=
  mul_nonneg (by norm_num) (smoothHolderConst_nonneg (by norm_num : (2 : ℝ) < 4))

/-- On a physical radius-`h` Euclidean chart, local L4 gradient control gives
oscillation at most `C h^(1/2)` times that gradient norm, with one fixed C for
ALL positive h. A smooth extension outside the chart ball is the input here;
the gradient seminorm only uses the original physical chart ball. -/
theorem two_dimensional_oscillation_le_fourth_gradient_norm
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (c : EuclideanSpace ℝ (Fin 2)) {h : ℝ} (hh : 0 < h)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ball c h) (hy : y ∈ ball c h) :
    |u x - u y| ≤ twoDimensionalFourthMorreyConstant * h ^ (1 / 2 : ℝ) *
      (eLpNorm (fun z => ‖fderiv ℝ u z‖) 4 (volume.restrict (ball c h))).toReal := by
  have hux := smooth_pointwise_holder_bound_explicit (by norm_num : (2 : ℝ) < 4) hh hu hx
  have huy := smooth_pointwise_holder_bound_explicit (by norm_num : (2 : ℝ) < 4) hh hu hy
  norm_num only [show (1 - (2 : ℝ) / 4) = 1 / 2 by norm_num,
    show ENNReal.ofReal (4 : ℝ) = 4 by norm_num, Real.norm_eq_abs] at hux huy
  have htriangle := dist_triangle (u x) (⨍ z in ball c h, u z ∂volume) (u y)
  simp only [Real.dist_eq, abs_sub_comm (⨍ z in ball c h, u z ∂volume) (u y)] at htriangle
  unfold twoDimensionalFourthMorreyConstant
  linarith

/-- A convenient energy-budget version on the same physical chart. -/
theorem two_dimensional_oscillation_le_of_fourth_gradient_norm_le
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (c : EuclideanSpace ℝ (Fin 2)) {h : ℝ} (hh : 0 < h)
    {B : ℝ} (hB : (eLpNorm (fun z => ‖fderiv ℝ u z‖) 4
      (volume.restrict (ball c h))).toReal ≤ B)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ball c h) (hy : y ∈ ball c h) :
    |u x - u y| ≤ twoDimensionalFourthMorreyConstant * B * h ^ (1 / 2 : ℝ) := by
  have hm := mul_le_mul_of_nonneg_left hB
    (mul_nonneg twoDimensionalFourthMorreyConstant_nonneg
      (Real.rpow_nonneg hh.le (1 / 2 : ℝ)))
  exact (two_dimensional_oscillation_le_fourth_gradient_norm hu c hh hx hy).trans
    (by simpa only [mul_assoc, mul_comm B] using hm)

end RicciFlow.Analysis.Sobolev
