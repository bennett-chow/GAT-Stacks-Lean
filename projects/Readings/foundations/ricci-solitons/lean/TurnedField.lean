/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Following a material arc on a sphere

Start at longitude q on the equator. Follow the height gradient turned
through θ towards x × north. Differentiate once with respect to flow
time and separately with respect to q, the label of a particle.
-/

open Real

namespace RicciFlow.Geometry.TurnedField

noncomputable section

def height (θ s : ℝ) : ℝ := tanh (s * cos θ)

def radius (θ s : ℝ) : ℝ := 1 / cosh (s * cos θ)

def lon (θ q s : ℝ) : ℝ := q - s * sin θ

def xCoord (θ q s : ℝ) : ℝ := radius θ s * cos (lon θ q s)

def yCoord (θ q s : ℝ) : ℝ := radius θ s * sin (lon θ q s)

variable (θ q s : ℝ)

-- BEGIN READER on_sphere
theorem on_sphere :
    xCoord θ q s ^ 2 + yCoord θ q s ^ 2 + height θ s ^ 2 = 1 := by
  have hr : radius θ s ^ 2 + height θ s ^ 2 = 1 := by
    unfold radius height
    rw [tanh_eq_sinh_div_cosh]
    have := cosh_pos (s * cos θ)
    field_simp
    linarith [cosh_sq_sub_sinh_sq (s * cos θ)]
  unfold xCoord yCoord
  rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  exact hr
-- END READER on_sphere

-- BEGIN READER initial_point
theorem initial_point :
    xCoord θ q 0 = cos q ∧ yCoord θ q 0 = sin q ∧ height θ 0 = 0 := by
  simp [xCoord, yCoord, lon, radius, height, tanh_eq_sinh_div_cosh]
-- END READER initial_point

private theorem linear_time (a : ℝ) : HasDerivAt (fun t => t * a) a s := by
  simpa using (hasDerivAt_id' s).mul_const a

-- BEGIN READER vertical
theorem vertical :
    HasDerivAt (height θ) (cos θ * (1 - height θ s ^ 2)) s := by
  have ht : height θ = fun t => sinh (t * cos θ) / cosh (t * cos θ) :=
    funext fun t => tanh_eq_sinh_div_cosh (t * cos θ)
  rw [ht]
  have hp := cosh_pos (s * cos θ)
  convert (linear_time s (cos θ)).sinh.div (linear_time s (cos θ)).cosh hp.ne' using 1
  field_simp
-- END READER vertical

-- BEGIN READER radial
theorem radial :
    HasDerivAt (radius θ) (-cos θ * height θ s * radius θ s) s := by
  have hp := cosh_pos (s * cos θ)
  unfold radius height
  rw [tanh_eq_sinh_div_cosh]
  convert (hasDerivAt_const s (1 : ℝ)).div (linear_time s (cos θ)).cosh hp.ne' using 1
  field_simp
  ring
-- END READER radial

-- BEGIN READER motion
theorem motion :
    HasDerivAt (xCoord θ q)
      (-cos θ * height θ s * xCoord θ q s + sin θ * yCoord θ q s) s ∧
    HasDerivAt (yCoord θ q)
      (-cos θ * height θ s * yCoord θ q s - sin θ * xCoord θ q s) s := by
  have h : HasDerivAt (lon θ q) (-sin θ) s := (linear_time s (sin θ)).const_sub q
  constructor
  · unfold xCoord yCoord
    convert (radial θ s).mul h.cos using 1
    ring
  unfold xCoord yCoord
  convert (radial θ s).mul h.sin using 1
  ring
-- END READER motion

def speed (θ s q : ℝ) : ℝ :=
  √((deriv (fun u => xCoord θ u s) q) ^ 2 + (deriv (fun u => yCoord θ u s) q) ^ 2 +
    (deriv (fun _ => height θ s) q) ^ 2)

def length (θ s lo hi : ℝ) : ℝ := ∫ q in lo..hi, speed θ s q

-- BEGIN READER speed_formula
theorem speed_formula : speed θ s q = radius θ s := by
  have hl : HasDerivAt (fun u => lon θ u s) 1 q :=
    (hasDerivAt_id' q).sub_const _
  have hx : HasDerivAt (fun u => xCoord θ u s) (-(yCoord θ q s)) q := by
    unfold xCoord yCoord
    convert hl.cos.const_mul (radius θ s) using 1
    ring
  have hy : HasDerivAt (fun u => yCoord θ u s) (xCoord θ q s) q := by
    unfold xCoord yCoord
    simpa using hl.sin.const_mul (radius θ s)
  have hr : 0 < radius θ s := one_div_pos.mpr (cosh_pos _)
  unfold speed
  rw [hx.deriv, hy.deriv, deriv_const, zero_pow (by decide : 2 ≠ 0), add_zero, neg_sq]
  unfold xCoord yCoord
  rw [mul_pow, mul_pow, ← mul_add, sin_sq_add_cos_sq, mul_one, sqrt_sq hr.le]
-- END READER speed_formula

-- BEGIN READER length_formula
theorem length_formula (lo hi : ℝ) : length θ s lo hi = (hi - lo) * radius θ s := by
  have he : speed θ s = fun _ => radius θ s := funext fun u => speed_formula θ u s
  rw [length, he, intervalIntegral.integral_const, smul_eq_mul]
-- END READER length_formula

-- BEGIN READER initial_rate
theorem initial_rate (lo hi : ℝ) :
    HasDerivAt (fun t => length θ t lo hi) 0 0 := by
  simp_rw [length_formula]
  simpa [height, tanh_eq_sinh_div_cosh] using (radial θ 0).const_mul (hi - lo)
-- END READER initial_rate

-- BEGIN READER rotation
theorem rotation (lo hi : ℝ) : length (π / 2) s lo hi = hi - lo := by
  simp [length_formula, radius]
-- END READER rotation

-- BEGIN READER shortening
theorem shortening {θ s lo hi : ℝ} (hθ : 0 ≤ θ) (ht : θ < π / 2) (hs : 0 < s)
    (hl : lo < hi) : length θ s lo hi < length θ 0 lo hi := by
  have hcos := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ht⟩
  have hc := one_lt_cosh.mpr (mul_pos hs hcos).ne'
  have hr : radius θ s < 1 := (div_lt_iff₀ (cosh_pos _)).mpr (by linarith)
  have h0 : radius θ 0 = 1 := by simp [radius]
  rw [length_formula, length_formula, h0]
  exact mul_lt_mul_of_pos_left hr (sub_pos.mpr hl)
-- END READER shortening

end

end RicciFlow.Geometry.TurnedField
