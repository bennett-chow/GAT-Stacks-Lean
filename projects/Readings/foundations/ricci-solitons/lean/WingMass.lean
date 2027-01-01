/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # The angular dependence of the volume of a folded sector

The variable a is half the opening angle. The radius is one. The
cut is at distance u along each edge. The integral uses the slice
density after folding. Its identification with a geometric limit
on a steady soliton is separate.
-/

open Set Real intervalIntegral Filter Topology

namespace RicciFlow.Geometry.WingMass

-- BEGIN READER slice_derivative
theorem slice_derivative {q v s : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun x => (x * √(1 - (q * x) ^ 2) + arcsin (q * x) / q - v * x ^ 2) / 2)
      (√(1 - (q * s) ^ 2) - v * s) s := by
  have h₁ := mul_pos hq hs.1
  have h₂ : q * s < 1 := lt_of_le_of_lt (mul_le_of_le_one_left hs.1.le hq') hs.2
  have h₃ : 0 < 1 - (q * s) ^ 2 := by nlinarith
  have h₄ := Real.sqrt_pos.mpr h₃
  have hd := (hasDerivAt_id' s).const_mul q
  have hsqrt := ((hd.pow 2).const_sub 1).sqrt h₃.ne'
  have harc := (Real.hasDerivAt_arcsin (by linarith : q * s ≠ -1) h₂.ne).comp s hd
  convert ((((hasDerivAt_id' s).mul hsqrt).add (harc.div_const q)).sub
    (((hasDerivAt_id' s).pow 2).const_mul v)).div_const 2 using 1
  · funext x
    simp
  dsimp only [Pi.pow_apply]
  have hsquare := Real.sq_sqrt h₃.le
  rw [mul_pow] at h₄ hsquare
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_pow]
  field_simp
  nlinarith only [hsquare]
-- END READER slice_derivative

-- BEGIN READER slice_integral
theorem slice_integral {q v u : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    8 * π * (∫ s in 0..u, √(1 - (q * s) ^ 2) - v * s) =
      4 * π * (u * √(1 - (q * u) ^ 2) + arcsin (q * u) / q - v * u ^ 2) := by
  rw [integral_eq_sub_of_hasDerivAt_of_le
    (f := fun x => (x * √(1 - (q * x) ^ 2) + arcsin (q * x) / q - v * x ^ 2) / 2)
    hu.1 (by fun_prop)
    (fun s hs => slice_derivative hq hq' ⟨hs.1, hs.2.trans_le hu.2⟩)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring
-- END READER slice_integral

-- BEGIN READER zero_opening
theorem zero_opening (u : ℝ) :
    8 * π * (∫ s in 0..u, √(1 - (sin 0 * s) ^ 2) - cos 0 * s) =
      4 * π * (2 * u - u ^ 2) := by
  simp only [sin_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, sqrt_one, cos_zero, one_mul]
  rw [integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => x - x ^ 2 / 2)
    (fun x _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · ring
  · convert (hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 2).div_const 2) using 1
    ring
-- END READER zero_opening

private theorem sin_positive {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) (π / 2)) : 0 < sin a :=
  sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2, pi_pos])

-- BEGIN READER sector_mass
theorem sector_mass {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (π / 2)) :
    8 * π * (∫ s in (0 : ℝ)..1, √(1 - (sin a * s) ^ 2) - cos a * s) =
      4 * π / sinc a := by
  rcases ha.1.eq_or_lt with h | h
  · subst a
    rw [zero_opening, sinc_zero]
    ring
  have hn : -(π / 2) ≤ a := by linarith [pi_pos]
  rw [slice_integral (sin_positive ⟨h, ha.2⟩) (sin_le_one a) (right_mem_Icc.mpr zero_le_one),
    mul_one, ← cos_sq', sqrt_sq (cos_nonneg_of_mem_Icc ⟨hn, ha.2⟩),
    arcsin_sin hn ha.2, sinc_of_ne_zero h.ne', div_div_eq_mul_div]
  ring
-- END READER sector_mass

-- BEGIN READER angular_numerator
theorem angular_numerator {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) (π / 2)) :
    0 < sin a - a * cos a := by
  have h : StrictMonoOn (fun x => sin x - x * cos x) (Icc (0 : ℝ) (π / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop)
    rw [interior_Icc]
    intro x hx
    erw [((hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (hasDerivAt_cos x))).deriv]
    linarith [mul_pos hx.1 (sin_positive ⟨hx.1, hx.2.le⟩)]
  simpa using h (left_mem_Icc.mpr (by positivity)) ⟨ha.1.le, ha.2⟩ ha.1
-- END READER angular_numerator

-- BEGIN READER mass_continuous
theorem mass_continuous :
    ContinuousOn (fun a => 4 * π / sinc a) (Icc (0 : ℝ) (π / 2)) := by
  refine continuousOn_const.div continuous_sinc.continuousOn ?_
  intro x hx
  rcases hx.1.eq_or_lt with h | h
  · simp [← h]
  · rw [sinc_of_ne_zero h.ne']
    exact (div_pos (sin_positive ⟨h, hx.2⟩) h).ne'
-- END READER mass_continuous

-- BEGIN READER determine_angle
theorem determine_angle :
    StrictMonoOn (fun a => 4 * π / sinc a) (Icc (0 : ℝ) (π / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) mass_continuous
  rw [interior_Icc]
  intro x hx
  have hx' : x ∈ Ioc (0 : ℝ) (π / 2) := ⟨hx.1, hx.2.le⟩
  have hs := sin_positive hx'
  have hg : (fun a => 4 * π * a / sin a) =ᶠ[nhds x] fun a => 4 * π / sinc a := by
    filter_upwards [Ioi_mem_nhds hx.1] with a ha
    rw [sinc_of_ne_zero (ne_of_gt ha), div_div_eq_mul_div]
  rw [((((hasDerivAt_id' x).const_mul (4 * π)).div (hasDerivAt_sin x) hs.ne').congr_of_eventuallyEq
    hg.symm).deriv]
  apply div_pos _ (sq_pos_of_pos hs)
  linarith [mul_pos (by positivity : 0 < 4 * π) (angular_numerator hx')]
-- END READER determine_angle

end RicciFlow.Geometry.WingMass
