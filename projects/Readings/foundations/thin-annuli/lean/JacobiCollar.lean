/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors (Codex-assisted)

Save this file beside lakefile.toml in DifferentialGeometry revision
bafefb7ce5ce7e40417641d67e6e95727b7bba1f and run: lake lean JacobiCollar.lean
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

open Set MeasureTheory

namespace RicciFlow.Book.JacobiCollar

private theorem wronskian_monotone {T modelK : ℝ} {K j j' q q' : ℝ → ℝ}
    (hj : ∀ x ∈ Icc 0 T, HasDerivAt j (j' x) x)
    (hj' : ∀ x ∈ Icc 0 T, HasDerivAt j' (-K x * j x) x)
    (hq : ∀ x ∈ Icc 0 T, HasDerivAt q (q' x) x)
    (hq' : ∀ x ∈ Icc 0 T, HasDerivAt q' (-modelK * q x) x)
    (hK : ∀ x ∈ Icc 0 T, K x ≤ modelK)
    (hjpos : ∀ x ∈ Ioo 0 T, 0 ≤ j x) (hqpos : ∀ x ∈ Ioo 0 T, 0 ≤ q x) :
    MonotoneOn (fun s => j' s * q s - q' s * j s) (Icc 0 T) := by
  let W := fun s => j' s * q s - q' s * j s
  have hW (x : ℝ) (hx : x ∈ Icc 0 T) :
      HasDerivAt W ((modelK - K x) * j x * q x) x := by
    convert (((hj' x hx).mul (hq x hx)).sub ((hq' x hx).mul (hj x hx))) using 1
    ring
  change MonotoneOn W (Icc 0 T)
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
    (fun x hx => (hW x hx).continuousAt.continuousWithinAt)
  · intro x hx
    exact (hW x (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hK x (Ioo_subset_Icc_self hx)))
      (hjpos x hx)) (hqpos x hx)

/-- Compare a scalar Jacobi solution with a positive model solution. Both
coefficients are measured along the same unit-speed geodesic. -/
private theorem ratio_monotone_before_zero {T modelK : ℝ} {K j j' q q' : ℝ → ℝ}
    (hT : 0 ≤ T)
    (hj : ∀ x ∈ Icc 0 T, HasDerivAt j (j' x) x)
    (hj' : ∀ x ∈ Icc 0 T, HasDerivAt j' (-K x * j x) x)
    (hq : ∀ x ∈ Icc 0 T, HasDerivAt q (q' x) x)
    (hq' : ∀ x ∈ Icc 0 T, HasDerivAt q' (-modelK * q x) x)
    (hK : ∀ x ∈ Icc 0 T, K x ≤ modelK)
    (hjpos : ∀ x ∈ Ioo 0 T, 0 ≤ j x)
    (hqpos : ∀ x ∈ Icc 0 T, 0 < q x)
    (hinitial : q' 0 * j 0 ≤ j' 0 * q 0) :
    j 0 / q 0 ≤ j T / q T := by
  let W := fun s => j' s * q s - q' s * j s
  have hWmono : MonotoneOn W (Icc 0 T) := wronskian_monotone hj hj' hq hq' hK hjpos
    (fun x hx => (hqpos x (Ioo_subset_Icc_self hx)).le)
  have hratio (x : ℝ) (hx : x ∈ Icc 0 T) :
      HasDerivAt (fun s => j s / q s) (W x / (q x) ^ 2) x := by
    convert (hj x hx).div (hq x hx) (hqpos x hx).ne' using 1
    dsimp [W]
    ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
    (fun x hx => (hratio x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hratio x (interior_subset hx)).hasDerivWithinAt) _
    (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  intro x hx
  have h0 : 0 ≤ W 0 := sub_nonneg.mpr hinitial
  exact div_nonneg (h0.trans (hWmono (left_mem_Icc.mpr hT) (interior_subset hx)
    (interior_subset hx).1)) (sq_nonneg _)

-- BEGIN READER model_lower_bound
/-- The model gives a positive lower bound all the way to T, including at any
putative first focal point. -/
theorem model_lower_bound {T modelK : ℝ} {K j j' q q' : ℝ → ℝ}
    (hT : 0 ≤ T) (hjc : Continuous j)
    (hj : ∀ x ∈ Icc 0 T, HasDerivAt j (j' x) x)
    (hj' : ∀ x ∈ Icc 0 T, HasDerivAt j' (-K x * j x) x)
    (hq : ∀ x ∈ Icc 0 T, HasDerivAt q (q' x) x)
    (hq' : ∀ x ∈ Icc 0 T, HasDerivAt q' (-modelK * q x) x)
    (hK : ∀ x ∈ Icc 0 T, K x ≤ modelK)
    (hqpos : ∀ x ∈ Icc 0 T, 0 < q x)
    (hstart : j 0 = q 0) (hslope : q' 0 ≤ j' 0) :
    q T ≤ j T := by
  have h0 := hqpos 0 (left_mem_Icc.mpr hT)
  have compare (u : ℝ) (hu : u ∈ Icc 0 T) (hpos : ∀ x ∈ Ioo 0 u, 0 ≤ j x) :
      q u ≤ j u := by
    have incl : Icc (0 : ℝ) u ⊆ Icc 0 T := Icc_subset_Icc_right hu.2
    have h := ratio_monotone_before_zero hu.1
      (fun x hx => hj x (incl hx)) (fun x hx => hj' x (incl hx))
      (fun x hx => hq x (incl hx)) (fun x hx => hq' x (incl hx))
      (fun x hx => hK x (incl hx)) hpos (fun x hx => hqpos x (incl hx)) (by
        rw [hstart]
        exact mul_le_mul_of_nonneg_right hslope h0.le)
    rw [hstart, div_self h0.ne', le_div_iff₀ (hqpos u hu), one_mul] at h
    exact h
  apply compare T (right_mem_Icc.mpr hT)
  intro x hx
  by_contra! hneg
  let bad := Icc (0 : ℝ) x ∩ {s | j s ≤ 0}
  have hb : IsCompact bad := isCompact_Icc.inter_right (isClosed_le hjc continuous_const)
  obtain ⟨u, hu⟩ := hb.exists_isLeast ⟨x, right_mem_Icc.mpr hx.1.le, hneg.le⟩
  obtain ⟨hu0, hux⟩ := hu.1.1
  have huT : u ∈ Icc 0 T := ⟨hu0, hux.trans hx.2.le⟩
  have he := compare u huT fun y hy => by
    by_contra! hyn
    exact (not_le_of_gt hy.2) (hu.2 ⟨⟨hy.1.le, hy.2.le.trans hux⟩, hyn.le⟩)
  exact (not_lt_of_ge hu.1.2) ((hqpos u huT).trans_le he)
-- END READER model_lower_bound

-- BEGIN READER collar_lower_bound
/-- A unit-speed inward normal starts with initial Jacobi slope at least -a
when the inward geodesic curvature of the boundary is at most a. -/
theorem collar_lower_bound {T a : ℝ} {K j j' : ℝ → ℝ}
    (hT : 0 ≤ T) (hjc : Continuous j)
    (hj : ∀ x ∈ Icc 0 T, HasDerivAt j (j' x) x)
    (hj' : ∀ x ∈ Icc 0 T, HasDerivAt j' (-K x * j x) x)
    (hK : ∀ x ∈ Icc 0 T, K x ≤ 1)
    (hmodel : ∀ x ∈ Icc 0 T, 0 < Real.cos x - a * Real.sin x)
    (hstart : j 0 = 1) (hslope : -a ≤ j' 0) :
    Real.cos T - a * Real.sin T ≤ j T := by
  refine model_lower_bound (modelK := 1) (q' := fun x => -Real.sin x - a * Real.cos x)
    hT hjc hj hj' ?_ ?_ hK hmodel ?_ ?_
  · intro x _
    exact (Real.hasDerivAt_cos x).sub ((Real.hasDerivAt_sin x).const_mul a)
  · intro x _
    convert (Real.hasDerivAt_sin x).neg.sub ((Real.hasDerivAt_cos x).const_mul a) using 1
    ring
  · simpa using hstart
  · simpa using hslope
-- END READER collar_lower_bound

-- BEGIN READER polar_slope
/-- In point-centered polar coordinates, compare a radial Jacobi factor with
sine on a chart where that factor is nonnegative. -/
theorem polar_slope {T : ℝ} {K j j' : ℝ → ℝ}
    (hT : 0 ≤ T) (hπ : T ≤ Real.pi)
    (hj : ∀ x ∈ Icc 0 T, HasDerivAt j (j' x) x)
    (hj' : ∀ x ∈ Icc 0 T, HasDerivAt j' (-K x * j x) x)
    (hK : ∀ x ∈ Icc 0 T, K x ≤ 1)
    (hjpos : ∀ x ∈ Ioo 0 T, 0 ≤ j x) (hstart : j 0 = 0) :
    Real.cos T * j T ≤ j' T * Real.sin T := by
  have hmono := wronskian_monotone (modelK := 1) hj hj'
    (fun x _ => Real.hasDerivAt_sin x)
    (fun x _ => by simpa using Real.hasDerivAt_cos x)
    hK hjpos (fun x hx => Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (hx.2.le.trans hπ))
  have h := hmono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simpa [hstart] using h
-- END READER polar_slope

-- BEGIN READER base_turning
/-- Integrate the radial Hessian bound along a unit-speed base whose two
endpoints are perpendicular to their radial sides. Here p is the derivative
of half the squared radial distance along the base. -/
theorem base_turning {L m R : ℝ} {p acc k : ℝ → ℝ} (hL : 0 ≤ L)
    (hd : ∀ x ∈ Icc 0 L, HasDerivAt p (acc x) x)
    (ha : IntervalIntegrable acc volume 0 L)
    (hk : IntervalIntegrable (fun x => |k x|) volume 0 L)
    (hend : p L = p 0)
    (hpoint : ∀ x ∈ Icc 0 L, m - R * |k x| ≤ acc x) :
    m * L ≤ R * ∫ x in (0 : ℝ)..L, |k x| := by
  have hdiff := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hd x (by simpa [uIcc_of_le hL] using hx)) ha
  have h := intervalIntegral.integral_mono_on hL
    (intervalIntegrable_const.sub (hk.const_mul R)) ha hpoint
  rw [hdiff, hend, sub_self, intervalIntegral.integral_sub intervalIntegrable_const
    (hk.const_mul R), intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at h
  linarith [mul_comm L m]
-- END READER base_turning

end RicciFlow.Book.JacobiCollar
