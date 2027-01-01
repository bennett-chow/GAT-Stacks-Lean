/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Convex perturbation of the Ricci norm on an expander

For positive s the Hessian of T ↦ Φ(‖T‖) has eigenvalues Φ''(s) and
Φ'(s)/s, where s = ‖T‖. We want the smaller one to be of order 1/√s
near zero but the function to grow at most linearly at infinity.
All estimates involving these derivatives below require s > 0.
-/

open Real

namespace RicciFlow.Geometry.ExpanderCorrection

noncomputable def correction (s : ℝ) : ℝ := s * √s / √(1 + s)

noncomputable def first (s : ℝ) : ℝ :=
  √s * (s + 3 / 2) / ((1 + s) * √(1 + s))

noncomputable def second (s : ℝ) : ℝ :=
  3 / (4 * √s * (1 + s) ^ 2 * √(1 + s))

variable {s : ℝ}

-- BEGIN READER size_bound
theorem size_bound (hs : 0 ≤ s) : 0 ≤ correction s ∧ correction s ≤ s := by
  unfold correction
  have h : √s ≤ √(1 + s) := sqrt_le_sqrt (by linarith)
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left h hs)⟩
-- END READER size_bound

-- BEGIN READER derivative
theorem derivative (hs : 0 < s) : HasDerivAt correction (first s) s := by
  have h := hasDerivAt_id' s
  have h1 : HasDerivAt (fun x => 1 + x) 1 s := h.const_add 1
  have d := (h.mul (h.sqrt hs.ne')).div
    (h1.sqrt (by positivity)) (by positivity)
  unfold correction first
  convert d using 1
  simp only [Pi.mul_apply]
  field_simp
  rw [sq_sqrt hs.le, sq_sqrt (by positivity : 0 ≤ 1 + s)]
  ring
-- END READER derivative

-- BEGIN READER second_derivative
theorem second_derivative (hs : 0 < s) : HasDerivAt first (second s) s := by
  have h := hasDerivAt_id' s
  have h1 : HasDerivAt (fun x => 1 + x) 1 s := h.const_add 1
  have d := ((h.sqrt hs.ne').mul (h.add_const (3 / 2))).div
    (h1.mul (h1.sqrt (by positivity))) (by simp only [Pi.mul_apply]; positivity)
  unfold first second
  convert d using 1
  simp only [Pi.mul_apply]
  field_simp
  rw [sq_sqrt hs.le, sq_sqrt (by positivity : 0 ≤ 1 + s)]
  ring
-- END READER second_derivative

-- BEGIN READER slope_bound
theorem slope_bound (hs : 0 < s) : 0 < first s ∧ first s ≤ 1 := by
  unfold first
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [one_mul]
  have ht : (√s * (s + 3 / 2)) ^ 2 ≤ ((1 + s) * √(1 + s)) ^ 2 := by
    rw [mul_pow, sq_sqrt hs.le, mul_pow, sq_sqrt (by positivity : 0 ≤ 1 + s)]
    nlinarith
  exact le_of_sq_le_sq ht (by positivity)
-- END READER slope_bound

-- BEGIN READER hessian_bound
theorem hessian_bound (hs : 0 < s) : 0 < second s ∧ second s ≤ first s / s := by
  unfold first second
  refine ⟨by positivity, ?_⟩
  field_simp
  rw [sq_sqrt hs.le]
  nlinarith [pow_pos hs 3]
-- END READER hessian_bound

/-- The chain rule after putting g = |∇T|², b = |∇s|², a = ⟨D T, T/s⟩
and y = D s. The error bound B comes from the tensor drift equation. -/
-- BEGIN READER norm_chain
theorem norm_chain {g b a y B : ℝ} (hs : 0 < s) (hc : b ≤ g)
    (ht : y = a + (g - b) / s) (ha : -B ≤ a) (hb : 0 ≤ B) :
    second s * g - B ≤ first s * y + second s * b + correction s := by
  obtain ⟨hp, hq⟩ := slope_bound hs
  have h₁ : -B ≤ first s * a :=
    (show -B ≤ first s * -B by nlinarith).trans (mul_le_mul_of_nonneg_left ha hp.le)
  have h₂ := mul_le_mul_of_nonneg_right (hessian_bound hs).2 (sub_nonneg.mpr hc)
  rw [ht, mul_add, show first s * ((g - b) / s) = first s / s * (g - b) by ring]
  linarith [(size_bound hs.le).1]
-- END READER norm_chain

/-- An explicit positive constant for the region 0 < s ≤ K. -/
noncomputable def floorCoeff (K : ℝ) := 3 / (4 * (1 + K) ^ 2 * √(1 + K))

-- BEGIN READER floor_bound
theorem floor_bound {K : ℝ} (hs : 0 < s) (hk : s ≤ K) :
    0 < floorCoeff K ∧ floorCoeff K ≤ second s * √s := by
  have : 0 < K := hs.trans_le hk
  unfold floorCoeff second
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 1 + s ≤ 1 + K := by linarith
  have m := mul_le_mul (pow_le_pow_left₀ (by positivity) h 2)
    (sqrt_le_sqrt h) (sqrt_nonneg _) (by positivity)
  linarith [mul_le_mul_of_nonneg_left m (sqrt_nonneg s)]
-- END READER floor_bound

-- BEGIN READER radial_gain
theorem radial_gain {x K G F A C : ℝ} (hs : 0 < s) (hk : s ≤ K)
    (hx : 0 < x) (hF : 0 ≤ F) (hA : 0 < A) (hC : 0 < C)
    (hsx : s ≤ C * x) (hG : A * F * x ^ 2 ≤ G) :
    (floorCoeff K * A / √C) * F * x * √x ≤ second s * G := by
  obtain ⟨hp, hf⟩ := floor_bound hs hk
  have hd := (hessian_bound hs).1
  have hc : floorCoeff K ≤ second s * (√C * √x) := by
    rw [← sqrt_mul hC.le]
    exact hf.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hsx) hd.le)
  calc
    _ ≤ (second s * (√C * √x) * A / √C) * F * x * √x := by gcongr
    _ = second s * (A * F * x ^ 2) := by
      field_simp
      rw [sq_sqrt hx.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hG hd.le
-- END READER radial_gain

end RicciFlow.Geometry.ExpanderCorrection
