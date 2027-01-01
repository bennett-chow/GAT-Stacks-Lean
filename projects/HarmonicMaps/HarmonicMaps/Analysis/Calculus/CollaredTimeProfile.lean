/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.AbsolutelyContinuousExtension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A collared affine time profile

The actual clamp is constant on the outer quarters, with middle-half speed 2/h.
Absolute continuity, the actual a.e. derivative, global derivative Lp, and both
time moments are derived. Nonzero constant tails do not imply global value Lp.
-/

section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Real

/-- The affine time coordinate compressed into the middle half of `[0,h]`. -/
def collaredTimeProfile (h t : ℝ) : ℝ :=
  projIcc (0 : ℝ) 1 (by norm_num) (2 * t / h - 1 / 2)

theorem collaredTimeProfile_mem (h t : ℝ) :
    collaredTimeProfile h t ∈ Icc (0 : ℝ) 1 :=
  (projIcc (0 : ℝ) 1 (by norm_num) (2 * t / h - 1 / 2)).property

theorem continuous_collaredTimeProfile (h : ℝ) :
    Continuous (collaredTimeProfile h) := by
  exact continuous_subtype_val.comp
    (continuous_projIcc.comp (by fun_prop))

theorem absolutelyContinuousOnInterval_collaredTimeProfile (h a b : ℝ) :
    AbsolutelyContinuousOnInterval (collaredTimeProfile h) a b := by
  have hclamp : LipschitzWith 1
      (fun t : ℝ => (projIcc (0 : ℝ) 1 (by norm_num) t : ℝ)) := by
    simpa only [one_mul, Function.comp_def] using
      (LipschitzWith.subtype_val (Icc (0 : ℝ) 1)).comp
        (LipschitzWith.projIcc (by norm_num : (0 : ℝ) ≤ 1))
  have hlin : ContDiff ℝ 1 (fun t : ℝ => 2 * t / h - 1 / 2) := by fun_prop
  exact hclamp.comp_absolutelyContinuousOnInterval
    hlin.contDiffOn.absolutelyContinuousOnInterval

theorem collaredTimeProfile_eq_zero {h t : ℝ} (hh : 0 < h) (ht : t ≤ h / 4) :
    collaredTimeProfile h t = 0 := by
  have hx : 2 * t / h - 1 / 2 ≤ 0 := by
    apply sub_nonpos.mpr
    apply (div_le_iff₀ hh).2
    linarith
  exact congrArg Subtype.val
    (projIcc_of_le_left (by norm_num : (0 : ℝ) ≤ 1) hx)

theorem collaredTimeProfile_eq_one {h t : ℝ} (hh : 0 < h) (ht : 3 * h / 4 ≤ t) :
    collaredTimeProfile h t = 1 := by
  have hx : 1 ≤ 2 * t / h - 1 / 2 := by
    have hd : (3 : ℝ) / 2 ≤ 2 * t / h := (le_div_iff₀ hh).2 (by linarith)
    linarith
  exact congrArg Subtype.val
    (projIcc_of_right_le (by norm_num : (0 : ℝ) ≤ 1) hx)

theorem collaredTimeProfile_eq_affine {h t : ℝ} (hh : 0 < h)
    (ht : t ∈ Icc (h / 4) (3 * h / 4)) :
    collaredTimeProfile h t = 2 * t / h - 1 / 2 := by
  have hx : 2 * t / h - 1 / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor
    · have hd : (1 : ℝ) / 2 ≤ 2 * t / h := (le_div_iff₀ hh).2 (by linarith [ht.1])
      linarith
    · have hd : 2 * t / h ≤ (3 : ℝ) / 2 := (div_le_iff₀ hh).2 (by linarith [ht.2])
      linarith
  exact congrArg Subtype.val (projIcc_of_mem (by norm_num) hx)

/-- The two corners are the only exceptional points for the derivative formula. -/
theorem deriv_collaredTimeProfile_ae {h : ℝ} (hh : 0 < h) :
    deriv (collaredTimeProfile h) =ᵐ[volume]
      (Ioo (h / 4) (3 * h / 4)).indicator (fun _ : ℝ => 2 / h) := by
  filter_upwards [(volume : Measure ℝ).ae_ne (h / 4),
    (volume : Measure ℝ).ae_ne (3 * h / 4)] with t ht0 ht1
  by_cases ht : t ∈ Ioo (h / 4) (3 * h / 4)
  · have heq : collaredTimeProfile h =ᶠ[𝓝 t]
        (fun s : ℝ => 2 * s / h - 1 / 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact collaredTimeProfile_eq_affine hh (Ioo_subset_Icc_self hs)
    rw [indicator_of_mem ht, heq.deriv_eq]
    simpa only [mul_one, id_eq] using
      ((((hasDerivAt_id t).const_mul 2).div_const h).sub_const (1 / 2)).deriv
  · rw [indicator_of_notMem ht]
    rcases le_total t (h / 4) with hleft | hright
    · have hlt : t < h / 4 := lt_of_le_of_ne hleft ht0
      have heq : collaredTimeProfile h =ᶠ[𝓝 t] (fun _ : ℝ => 0) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
        exact collaredTimeProfile_eq_zero hh hs.le
      exact heq.deriv_eq.trans (deriv_const t 0)
    · have hgt : h / 4 < t := lt_of_le_of_ne hright ht0.symm
      have hge : 3 * h / 4 ≤ t := not_lt.mp (fun hlt => ht ⟨hgt, hlt⟩)
      have hlt : 3 * h / 4 < t := lt_of_le_of_ne hge ht1.symm
      have heq : collaredTimeProfile h =ᶠ[𝓝 t] (fun _ : ℝ => 1) := by
        filter_upwards [isOpen_Ioi.mem_nhds hlt] with s hs
        exact collaredTimeProfile_eq_one hh hs.le
      exact heq.deriv_eq.trans (deriv_const t 1)

/-- The derivative, rather than the values with their nonzero constant tail,
belongs to every global Lp space. -/
theorem memLp_deriv_collaredTimeProfile {h : ℝ} (hh : 0 < h) (p : ℝ≥0∞) :
    MemLp (deriv (collaredTimeProfile h)) p volume := by
  have hi : MemLp ((Ioo (h / 4) (3 * h / 4)).indicator (fun _ : ℝ => 2 / h))
      p volume :=
    memLp_indicator_const p measurableSet_Ioo (2 / h) (Or.inr (by simp))
  exact (memLp_congr_ae (deriv_collaredTimeProfile_ae hh)).2 hi

/-- The clamp has the same first time moment as the uncollared affine profile. -/
theorem integral_collaredTimeProfile {h : ℝ} (hh : 0 < h) :
    (∫ t in Icc 0 h, collaredTimeProfile h t) = h / 2 := by
  have hc := continuous_collaredTimeProfile h
  have h0 : (∫ t in (0 : ℝ)..(h / 4), collaredTimeProfile h t) = 0 := by
    calc
      _ = ∫ _ in (0 : ℝ)..(h / 4), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact collaredTimeProfile_eq_zero hh
          ((show t ∈ Icc 0 (h / 4) from by
            simpa only [uIcc_of_le (by positivity : (0 : ℝ) ≤ h / 4)] using ht).2)
      _ = 0 := by simp
  have h1 : (∫ t in (3 * h / 4)..h, collaredTimeProfile h t) = h / 4 := by
    calc
      _ = ∫ _ in (3 * h / 4)..h, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact collaredTimeProfile_eq_one hh
          ((show t ∈ Icc (3 * h / 4) h from by
            simpa only [uIcc_of_le (by linarith : 3 * h / 4 ≤ h)] using ht).1)
      _ = h / 4 := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
  have hm : (∫ t in (h / 4)..(3 * h / 4), collaredTimeProfile h t) = h / 4 := by
    calc
      _ = ∫ t in (h / 4)..(3 * h / 4), (2 * t / h - 1 / 2) := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact collaredTimeProfile_eq_affine hh (by
          simpa only [uIcc_of_le (by linarith : h / 4 ≤ 3 * h / 4)] using ht)
      _ = h / 4 := by
        rw [intervalIntegral.integral_sub
          ((show Continuous (fun t : ℝ => 2 * t / h) by fun_prop).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _),
          intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
          integral_id, intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        field_simp [hh.ne']
        ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh.le,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (0 : ℝ) (h / 4)) (hc.intervalIntegrable (h / 4) h),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (h / 4) (3 * h / 4))
      (hc.intervalIntegrable (3 * h / 4) h), h0, hm, h1]
  ring

/-- Compression into the middle half doubles the integrated squared speed. -/
theorem integral_sq_deriv_collaredTimeProfile {h : ℝ} (hh : 0 < h) :
    (∫ t in Icc 0 h, (deriv (collaredTimeProfile h) t) ^ 2) = 2 / h := by
  have heq : (fun t => (deriv (collaredTimeProfile h) t) ^ 2) =ᵐ[volume]
      (Ioo (h / 4) (3 * h / 4)).indicator (fun _ : ℝ => (2 / h) ^ 2) := by
    filter_upwards [deriv_collaredTimeProfile_ae hh] with t ht
    rw [ht]
    by_cases hm : t ∈ Ioo (h / 4) (3 * h / 4)
    · simp only [indicator_of_mem hm]
    · simp only [indicator_of_notMem hm, zero_pow two_ne_zero]
  rw [integral_congr_ae (ae_restrict_of_ae heq), integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo]
  have hs : Ioo (h / 4) (3 * h / 4) ∩ Icc (0 : ℝ) h =
      Ioo (h / 4) (3 * h / 4) := by
    apply inter_eq_left.mpr
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hs, setIntegral_const, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 3 * h / 4 - h / 4), smul_eq_mul]
  field_simp [hh.ne']
  ring

end Real

end
end
