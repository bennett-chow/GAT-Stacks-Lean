/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Escape speed on a flying wing

The first two theorems use scalar functions on a normal segment. The third
compares derivatives along an orbit. The distance derivative, curvature
identities, normal Jacobi equation and concavity are geometric inputs.
No differentiability of the distance at cut points is asserted.
-/

open MeasureTheory Set

namespace RicciFlow.Geometry.WingRadius

-- BEGIN READER tangent
/-- A concave profile with endpoint height h and slope k lies below this
constant on the entire segment, even when the terminal slope is negative. -/
theorem tangent {H h k s J : ℝ} (hh : 0 < h) (hl : 2 * h ≤ H)
    (hk : -h ≤ H * k) (hu : H * k ≤ h) (hs : s ∈ Icc 0 H)
    (ht : J ≤ h + k * (s - H)) :
    J ≤ 2 * h * (1 - k) := by
  rcases le_total 0 k with hp | hn
  · have hk' : 2 * h * k ≤ h := (mul_le_mul_of_nonneg_right hl hp).trans hu
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr hs.2)]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hn hs.1,
      mul_nonpos_of_nonneg_of_nonpos hh.le hn]
-- END READER tangent

-- BEGIN READER escape
/-- J is the length of the rotation field, v its first derivative, K the mixed
sectional curvature, r radial Ricci and V the first variation of distance.
The Jacobi equation and comparison give the speed bound, in product form. -/
theorem escape {H h V : ℝ} {J v K r : ℝ → ℝ}
    (hh : 0 < h) (hl : 2 * h ≤ H)
    (hlo : -h ≤ H * v H) (hhi : H * v H ≤ h)
    (ht : ∀ s ∈ Icc 0 H, J s ≤ h + v H * (s - H))
    (hK : ∀ s ∈ Icc 0 H, 0 ≤ K s ∧ K s ≤ r s)
    (hzero : v 0 = 1)
    (hjac : ∀ s ∈ Icc 0 H, HasDerivAt v (-(K s * J s)) s)
    (hI : IntervalIntegrable (fun s => K s * J s) volume 0 H)
    (hr : IntervalIntegrable r volume 0 H)
    (hd : V = ∫ s in (0 : ℝ)..H, r s) :
    1 ≤ 2 * h * V := by
  have hH : 0 ≤ H := by linarith
  have hv : 0 < 1 - v H := by
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ v H by linarith) hH]
  have hpos : 0 < 2 * h * (1 - v H) := mul_pos (by linarith) hv
  have hfund : (∫ s in (0 : ℝ)..H, K s * J s) = 1 - v H := by
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := v) (f' := fun s => -(K s * J s))
      (fun s hs => hjac s (by rwa [uIcc_of_le hH] at hs)) hI.neg
    rw [intervalIntegral.integral_neg, hzero] at e
    linarith
  have hle : (∫ s in (0 : ℝ)..H, K s * J s) ≤
      ∫ s in (0 : ℝ)..H, (2 * h * (1 - v H)) * r s := by
    apply intervalIntegral.integral_mono_on hH hI (hr.const_mul _)
    intro s hs
    rw [mul_comm (K s)]
    exact mul_le_mul (tangent hh hl hlo hhi hs (ht s hs))
      (hK s hs).2 (hK s hs).1 hpos.le
  rw [hfund, intervalIntegral.integral_const_mul, ← hd] at hle
  apply le_of_mul_le_mul_left _ hv
  nlinarith only [hle]
-- END READER escape

-- BEGIN READER reciprocal
/-- At a differentiability time the reciprocal difference has nonnegative
derivative. Here B is the coefficient of the quadratic scalar bound. -/
theorem reciprocal {u H : ℝ → ℝ} {t B w V : ℝ}
    (hu : 0 < u t) (hH : 0 < H t) (hB : 0 ≤ B)
    (hlog : HasDerivAt u (u t * w) t)
    (hd : HasDerivAt H V t)
    (hcurv : 2 * w * H t ^ 2 ≤ B)
    (hes : 1 ≤ 2 * u t * V) :
    ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt (fun s => 1 / u s - B / H s) d t := by
  have h := (((hasDerivAt_const t (1 : ℝ)).fun_div hlog hu.ne')).sub
    ((hasDerivAt_const t B).fun_div hd hH.ne')
  refine ⟨_, ?_, h⟩
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hcurv hu.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hes hB) hu.le]
-- END READER reciprocal

end RicciFlow.Geometry.WingRadius
