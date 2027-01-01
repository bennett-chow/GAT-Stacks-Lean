/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Two cap areas on the shrinking sphere times a fixed circle

The polar integrals and the least absolute signed area of all integral
translates identify the two candidates. Their minimum has distinct one-sided
derivatives at the equator. The geometric passage from a disk to its translate
uses the degree of its projection capped off along the prescribed rim.
-/

noncomputable section
open Set Filter Real
open scoped Topology Interval

namespace RicciFlow.Geometrization.LatitudeDiskSwitch

/-- The area of the northern cap in the product flow at time s. -/
def north (s : ℝ) : ℝ := 2 * π * (1 - 2*s) * (1 + sin s)

/-- The area of the southern cap with the same latitude as rim. -/
def south (s : ℝ) : ℝ := 2 * π * (1 - 2*s) * (1 - sin s)

/-- The Gram area of two tangent vectors in product orthonormal coordinates
dominates the absolute area determinant of their two horizontal projections. -/
theorem projected_area_le (x y u X Y U : ℝ) :
    |x*Y-y*X| ≤ √((x^2+y^2+u^2)*(X^2+Y^2+U^2) - (x*X+y*Y+u*U)^2) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  nlinarith only [sq_nonneg (x*U-u*X), sq_nonneg (y*U-u*Y)]

/-- The actual polar integrals to the two poles give these areas. -/
theorem polar_cap_areas (s : ℝ) :
    2*π*(1-2*s) * (∫ u in 0..(π/2+s), sin u) = north s ∧
    2*π*(1-2*s) * (∫ u in (π/2+s)..π, sin u) = south s := by
  simp only [integral_sin, north, south, cos_add, cos_zero, cos_pi, cos_pi_div_two,
    sin_pi_div_two, zero_mul, one_mul, zero_sub]
  constructor <;> ring

/-- Degree gives all signed projected areas the form N + k Ω. The least
absolute value among these integral translates is attained at 0 or -1. -/
theorem least_absolute_signed_area {N Ω : ℝ} (hN : 0 ≤ N) (hΩ : N ≤ Ω) :
    IsLeast (range (fun k : ℤ => |N + (k:ℝ)*Ω|)) (min N (Ω-N)) := by
  have hpos : 0 ≤ Ω := hN.trans hΩ
  constructor
  · rcases le_total N (Ω-N) with h | h
    · refine ⟨0, ?_⟩
      simp [min_eq_left h, abs_of_nonneg hN]
    · refine ⟨-1, ?_⟩
      simp [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr hΩ), ← sub_eq_add_neg]
  · rintro _ ⟨k, rfl⟩
    change min N (Ω-N) ≤ |N + (k:ℝ)*Ω|
    by_cases hz : 0 ≤ k
    · have hk : 0 ≤ (k:ℝ) := by exact_mod_cast hz
      have ha : 0 ≤ (k:ℝ)*Ω := mul_nonneg hk hpos
      rw [abs_of_nonneg (by linarith)]
      exact (min_le_left _ _).trans (by linarith)
    · have hk : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have ha := mul_le_mul_of_nonneg_right hk hpos
      rw [abs_of_nonpos (by linarith)]
      exact (min_le_right _ _).trans (by linarith)

private theorem cap_rates :
    HasDerivAt north (-2*π) 0 ∧ HasDerivAt south (-6*π) 0 := by
  have da := ((hasDerivAt_id (0:ℝ)).const_mul 2).const_sub 1
  have dn := (da.const_mul (2*π)).fun_mul ((hasDerivAt_sin 0).const_add 1)
  have ds := (da.const_mul (2*π)).fun_mul ((hasDerivAt_sin 0).const_sub 1)
  change HasDerivAt north _ 0 at dn
  change HasDerivAt south _ 0 at ds
  constructor
  · convert dn using 1
    norm_num
    ring
  · convert ds using 1
    norm_num
    ring

/-- Compute both one-sided derivatives of the minimum of the two cap areas. -/
theorem least_area_slopes :
    HasDerivWithinAt (fun s => min (north s) (south s)) (-2*π) (Iic 0) 0 ∧
    HasDerivWithinAt (fun s => min (north s) (south s)) (-6*π) (Ici 0) 0 := by
  have small : ∀ᶠ s : ℝ in 𝓝 0, -(1/4:ℝ) < s ∧ s < 1/4 :=
    (Ioo_mem_nhds (by norm_num) (by norm_num))
  constructor
  · apply cap_rates.1.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Iic
    filter_upwards [self_mem_nhdsWithin, small.filter_mono nhdsWithin_le_nhds] with s hs hsmall
    rcases hsmall with ⟨hlo, hhi⟩
    have hscale : 0 ≤ 1-2*s := by linarith
    have hs' : s ≤ 0 := hs
    have hsin := sin_nonpos_of_nonpos_of_neg_pi_le hs' (by linarith [Real.two_le_pi])
    apply min_eq_left
    unfold north south
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · apply cap_rates.2.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [self_mem_nhdsWithin, small.filter_mono nhdsWithin_le_nhds] with s hs hsmall
    rcases hsmall with ⟨hlo, hhi⟩
    have hscale : 0 ≤ 1-2*s := by linarith
    have hs' : 0 ≤ s := hs
    have hsin := sin_nonneg_of_nonneg_of_le_pi hs' (by linarith [Real.two_le_pi])
    apply min_eq_right
    unfold north south
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The two smooth upper supports touch at the equator, where their true
minimum fails to be differentiable. -/
theorem least_area_corner :
    north 0 = south 0 ∧ ¬ DifferentiableAt ℝ (fun s => min (north s) (south s)) 0 := by
  refine ⟨by simp [north, south], ?_⟩
  intro hd
  have hl := uniqueDiffOn_Iic (0:ℝ) 0 self_mem_Iic
  have hr := uniqueDiffOn_Ici (0:ℝ) 0 self_mem_Ici
  have left := (hd.hasDerivAt.hasDerivWithinAt.derivWithin hl).symm.trans
    (least_area_slopes.1.derivWithin hl)
  have right := (hd.hasDerivAt.hasDerivWithinAt.derivWithin hr).symm.trans
    (least_area_slopes.2.derivWithin hr)
  linarith [Real.pi_pos]

end RicciFlow.Geometrization.LatitudeDiskSwitch

#print axioms RicciFlow.Geometrization.LatitudeDiskSwitch.projected_area_le
#print axioms RicciFlow.Geometrization.LatitudeDiskSwitch.polar_cap_areas
#print axioms RicciFlow.Geometrization.LatitudeDiskSwitch.least_absolute_signed_area
#print axioms RicciFlow.Geometrization.LatitudeDiskSwitch.least_area_slopes
#print axioms RicciFlow.Geometrization.LatitudeDiskSwitch.least_area_corner
