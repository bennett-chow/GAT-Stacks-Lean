/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Analysis.Integration.PolarDisk
import Mathlib.Tactic

/-!
# Sliding an ellipse boundary

The four entries of a first-order disk variation act on the pullback metric.
Changing integration variables supplies the inverse Jacobian factor.
-/
noncomputable section
namespace RicciFlow.Geometry.SlidingEllipse
open MeasureTheory Set DifferentialGeometry.Analysis

/-- The squared denominator of the disk map, with horizontal and vertical scales a,b. -/
def denominator (a b x y : ℝ) : ℝ := 1 + (a ^ 2 - 1) * x ^ 2 + (b ^ 2 - 1) * y ^ 2

-- BEGIN READER disk_defect
theorem disk_defect (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : x ^ 2 + y ^ 2 ≤ 1) :
    0 < denominator a b x y ∧
      1 - ((a * x / Real.sqrt (denominator a b x y)) ^ 2 +
        (b * y / Real.sqrt (denominator a b x y)) ^ 2) =
      (1 - x ^ 2 - y ^ 2) / denominator a b x y := by
  have hd : 0 < denominator a b x y := by
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · simp [denominator, hx, hy]
      · unfold denominator
        nlinarith [sq_pos_of_ne_zero (mul_ne_zero hb.ne' hy),
          show (b * y) ^ 2 = b ^ 2 * y ^ 2 by ring, hx, h]
    · have hpos := sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx)
      unfold denominator
      nlinarith [sq_nonneg (b * y), hpos]
  refine ⟨hd, ?_⟩
  rw [div_pow, div_pow, Real.sq_sqrt hd.le]
  field_simp
  unfold denominator
  ring
-- END READER disk_defect

/-- The metric energy density of I+t DV after the change of integration variables. -/
def changedDensity (A Q B p q r s t : ℝ) : ℝ :=
  (A * ((1 + t * p) ^ 2 + (t * q) ^ 2) +
    2 * Q * ((1 + t * p) * (t * r) + (t * q) * (1 + t * s)) +
    B * ((t * r) ^ 2 + (1 + t * s) ^ 2)) /
  (2 * ((1 + t * p) * (1 + t * s) - (t * q) * (t * r)))

-- BEGIN READER changed_density_derivative
theorem changed_density_derivative (A Q B p q r s : ℝ) :
    HasDerivAt (changedDensity A Q B p q r s)
      ((A - B) * (p - s) / 2 + Q * (q + r)) 0 := by
  have linear : ∀ v : ℝ, HasDerivAt (fun t : ℝ => t * v) v 0 := by
    intro v; simpa using (hasDerivAt_id (0 : ℝ)).mul_const v
  have P := (linear p).const_add 1
  have S := (linear s).const_add 1
  have h₁ := ((P.pow 2).add ((linear q).pow 2)).const_mul A
  have h₂ := ((P.mul (linear r)).add ((linear q).mul S)).const_mul (2 * Q)
  have h₃ := (((linear r).pow 2).add (S.pow 2)).const_mul B
  have h₄ := ((P.mul S).sub ((linear q).mul (linear r))).const_mul 2
  have hv := ((h₁.add h₂).add h₃).div h₄ (by norm_num)
  convert hv using 1
  · rfl
  · norm_num
    ring
-- END READER changed_density_derivative

-- BEGIN READER ellipse_infinitesimal
theorem ellipse_infinitesimal (a b x y : ℝ) :
    HasDerivAt
      (changedDensity (a ^ 2) 0 (b ^ 2) (1 - 3 * x ^ 2 + y ^ 2) (2 * x * y)
        (-2 * x * y) (-1 - x ^ 2 + 3 * y ^ 2))
      ((a ^ 2 - b ^ 2) * (1 - (x ^ 2 + y ^ 2))) 0 := by
  convert changed_density_derivative (a ^ 2) 0 (b ^ 2)
    (1 - 3 * x ^ 2 + y ^ 2) (2 * x * y) (-2 * x * y) (-1 - x ^ 2 + 3 * y ^ 2) using 1
  ring
-- END READER ellipse_infinitesimal

-- BEGIN READER ellipse_variation_integral
theorem ellipse_variation_integral (a b : ℝ) :
    (∫ z in Metric.ball (0 : ℂ) 1, (a ^ 2 - b ^ 2) * (1 - ‖z‖ ^ 2)) =
      Real.pi / 2 * (a ^ 2 - b ^ 2) := by
  have hc : Continuous (fun z : ℂ => 1 - ‖z‖ ^ 2) := by fun_prop
  have hi : IntegrableOn (fun z : ℂ => 1 - ‖z‖ ^ 2) (Metric.ball 0 1) volume :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
      Metric.ball_subset_closedBall
  rw [MeasureTheory.integral_const_mul, integral_ball_zero_eq_integral_circle hi]
  have hr : (∫ r in Ioo (0 : ℝ) 1, r • ∫ θ in Ioo (-Real.pi) Real.pi,
      (1 - ‖circleMap 0 r θ‖ ^ 2)) = 2 * Real.pi * ∫ r in (0 : ℝ)..1, (r - r ^ 3) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    simp only [norm_circleMap_zero, abs_of_pos hr.1, setIntegral_const, measureReal_def,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi),
      smul_eq_mul]
    ring
  have ih₁ : IntervalIntegrable (fun r : ℝ => r) volume 0 1 := continuous_id.intervalIntegrable 0 1
  have ih₃ : IntervalIntegrable (fun r : ℝ => r ^ 3) volume 0 1 :=
    (continuous_id.pow 3).intervalIntegrable 0 1
  rw [hr, intervalIntegral.integral_sub ih₁ ih₃]
  norm_num [integral_id, integral_pow]
  ring
-- END READER ellipse_variation_integral
end RicciFlow.Geometry.SlidingEllipse

set_option linter.hashCommand false
#check @RicciFlow.Geometry.SlidingEllipse.disk_defect
#print axioms RicciFlow.Geometry.SlidingEllipse.disk_defect
#check @RicciFlow.Geometry.SlidingEllipse.changed_density_derivative
#print axioms RicciFlow.Geometry.SlidingEllipse.changed_density_derivative
#check @RicciFlow.Geometry.SlidingEllipse.ellipse_infinitesimal
#print axioms RicciFlow.Geometry.SlidingEllipse.ellipse_infinitesimal
#check @RicciFlow.Geometry.SlidingEllipse.ellipse_variation_integral
#print axioms RicciFlow.Geometry.SlidingEllipse.ellipse_variation_integral
