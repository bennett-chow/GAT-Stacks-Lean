/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # The tail weight of a truncation

For a truncation `φ` at scale `Z` and `0 < κ`, the continuous weight
`ψ(r) = min 1 (max 0 ((|r| - (Z/2 - κ)) / κ))` vanishes for `|r| ≤ Z/2 - κ`, equals one
for `|r| ≥ Z/2`, and dominates the truncation defects `|φ''|`, `(1 - φ')²` and
`|r - φ r| / |r|`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace RicciFlow.Bamler.Structure

/-- The continuous tail weight. -/
def tailWeight (Z κ r : ℝ) : ℝ := min 1 (max 0 ((|r| - (Z / 2 - κ)) / κ))

theorem continuous_tailWeight (Z κ : ℝ) : Continuous (tailWeight Z κ) := by
  unfold tailWeight
  fun_prop

theorem tailWeight_le_one (Z κ r : ℝ) : tailWeight Z κ r ≤ 1 := min_le_left _ _

theorem tailWeight_nonneg (Z κ r : ℝ) : 0 ≤ tailWeight Z κ r :=
  le_min zero_le_one (le_max_left _ _)

theorem tailWeight_support {Z κ r : ℝ} (hκ : 0 < κ) (h : tailWeight Z κ r ≠ 0) :
    Z / 2 - κ ≤ |r| := by
  by_contra hlt
  rw [not_le] at hlt
  apply h
  have hneg : (|r| - (Z / 2 - κ)) / κ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hκ.le
  unfold tailWeight
  rw [max_eq_left hneg, min_eq_right zero_le_one]

theorem tailWeight_eq_one {Z κ r : ℝ} (hκ : 0 < κ) (h : Z / 2 ≤ |r|) :
    tailWeight Z κ r = 1 := by
  have hge : 1 ≤ (|r| - (Z / 2 - κ)) / κ := by
    rw [le_div_iff₀ hκ]; linarith
  unfold tailWeight
  rw [max_eq_right (zero_le_one.trans hge), min_eq_left hge]

variable {Z κ C₂ : ℝ} {φ : ℝ → ℝ}

theorem deriv_eq_one_of_id (hφid : ∀ r, |r| ≤ Z / 2 → φ r = r) {r : ℝ} (hr : |r| < Z / 2) :
    deriv φ r = 1 := by
  have hev : φ =ᶠ[𝓝 r] id := by
    have hmem : Ioo (-(Z / 2)) (Z / 2) ∈ 𝓝 r := by
      rw [abs_lt] at hr
      exact Ioo_mem_nhds hr.1 hr.2
    filter_upwards [hmem] with y hy
    exact hφid y (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
  rw [hev.deriv_eq, deriv_id]

theorem abs_second_le_tailWeight (hκ : 0 < κ) (hC : 0 ≤ C₂ / Z)
    (hφ2 : ∀ r, |deriv (deriv φ) r| ≤ C₂ / Z)
    (hφ2i : ∀ r, |r| < Z / 2 → deriv (deriv φ) r = 0) (r : ℝ) :
    |deriv (deriv φ) r| ≤ C₂ / Z * tailWeight Z κ r := by
  rcases lt_or_ge |r| (Z / 2) with hr | hr
  · rw [hφ2i r hr, abs_zero]
    exact mul_nonneg hC (tailWeight_nonneg Z κ r)
  · rw [tailWeight_eq_one hκ hr, mul_one]
    exact hφ2 r

theorem one_sub_deriv_sq_le_tailWeight (hκ : 0 < κ) (hφid : ∀ r, |r| ≤ Z / 2 → φ r = r)
    (hφd : ∀ r, deriv φ r ∈ Icc (0 : ℝ) 1) (r : ℝ) :
    (1 - deriv φ r) ^ 2 ≤ tailWeight Z κ r := by
  rcases lt_or_ge |r| (Z / 2) with hr | hr
  · rw [deriv_eq_one_of_id hφid hr, sub_self, zero_pow two_ne_zero]
    exact tailWeight_nonneg Z κ r
  · rw [tailWeight_eq_one hκ hr]
    have h := hφd r
    nlinarith only [h.1, h.2]

theorem abs_sub_le_tailWeight_mul (hκ : 0 < κ) (hφ : ContDiff ℝ ∞ φ)
    (hφid : ∀ r, |r| ≤ Z / 2 → φ r = r)
    (hφd : ∀ r, deriv φ r ∈ Icc (0 : ℝ) 1) (hZ : 0 ≤ Z) (r : ℝ) :
    |r - φ r| ≤ tailWeight Z κ r * |r| := by
  rcases lt_or_ge |r| (Z / 2) with hr | hr
  · rw [hφid r hr.le, sub_self, abs_zero]
    exact mul_nonneg (tailWeight_nonneg Z κ r) (abs_nonneg r)
  rw [tailWeight_eq_one hκ hr, one_mul]
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hmono : Monotone φ := monotone_of_deriv_nonneg hdiff (fun x => (hφd x).1)
  have hρd : ∀ x, deriv (fun y => y - φ y) x = 1 - deriv φ x :=
    fun x => (hasDerivAt_id' x |>.sub (hdiff x).hasDerivAt).deriv
  have hρmono : Monotone (fun y => y - φ y) :=
    monotone_of_deriv_nonneg (differentiable_id.sub hdiff)
      (fun x => by rw [hρd]; linarith [(hφd x).2])
  have h0 : φ 0 = 0 := hφid 0 (by rw [abs_zero]; positivity)
  rcases le_total 0 r with hr0 | hr0
  · have h1 := hmono hr0
    have h2 := hρmono hr0
    simp only [h0, sub_zero] at h1 h2
    rw [abs_of_nonneg h2, abs_of_nonneg hr0]
    linarith
  · have h1 := hmono hr0
    have h2 := hρmono hr0
    simp only [h0, sub_zero] at h1 h2
    rw [abs_of_nonpos h2, abs_of_nonpos hr0]
    linarith

theorem deriv_sub_self_eq (hφ : ContDiff ℝ ∞ φ) :
    deriv (fun y => y - φ y) = fun x => 1 - deriv φ x := by
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  funext x
  exact (hasDerivAt_id' x |>.sub (hdiff x).hasDerivAt).deriv

theorem abs_deriv_sub_self_le (hφ : ContDiff ℝ ∞ φ) (hφd : ∀ r, deriv φ r ∈ Icc (0 : ℝ) 1)
    (r : ℝ) : |deriv (fun y => y - φ y) r| ≤ 1 := by
  rw [deriv_sub_self_eq hφ, abs_le]
  constructor <;> linarith [(hφd r).1, (hφd r).2]

theorem abs_second_sub_self_le (hκ : 0 < κ) (hφ : ContDiff ℝ ∞ φ) (hC : 0 ≤ C₂ / Z)
    (hφ2 : ∀ r, |deriv (deriv φ) r| ≤ C₂ / Z)
    (hφ2i : ∀ r, |r| < Z / 2 → deriv (deriv φ) r = 0) (r : ℝ) :
    |deriv (deriv (fun y => y - φ y)) r| ≤ C₂ / Z * tailWeight Z κ r := by
  rw [deriv_sub_self_eq hφ, deriv_const_sub, abs_neg]
  exact abs_second_le_tailWeight hκ hC hφ2 hφ2i r

end RicciFlow.Bamler.Structure
