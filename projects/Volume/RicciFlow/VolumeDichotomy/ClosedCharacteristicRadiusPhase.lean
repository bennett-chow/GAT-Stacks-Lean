/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalRadiusCutoff
import Mathlib.Tactic.FieldSimp

/-! # The parabolically normalized actual radius phase

Use the square of the capped original radius. The original squared-time law
then gives time scale r⁻², while the spatial unit law gives scale r⁻¹.
Infinite radii are retained by the cap, without an all-finite assumption.
-/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace RicciFlow.VolumeDichotomy

/-- The raw phase for a joint radius cutoff, with thresholds r and2r. -/
def characteristicRadiusPhase (r : ℝ) (ρ : ℝ≥0∞) : ℝ :=
  ((min ρ (ENNReal.ofReal (2 * r))).toReal ^ 2 - r ^ 2) / (3 * r ^ 2)

private theorem capped_radius_sq (r : ℝ) (hr : 0 < r) (ρ : ℝ≥0∞) :
    (min ρ (ENNReal.ofReal (2 * r))).toReal ^ 2 =
      (min (ρ ^ 2) (ENNReal.ofReal (4 * r ^ 2))).toReal := by
  have powers : (min ρ (ENNReal.ofReal (2 * r))) ^ 2 =
      min (ρ ^ 2) ((ENNReal.ofReal (2 * r)) ^ 2) := by
    by_cases h : ρ ≤ ENNReal.ofReal (2 * r)
    · rw [min_eq_left h, min_eq_left (pow_le_pow_left' h 2)]
    · have h' := le_of_not_ge h
      rw [min_eq_right h', min_eq_right (pow_le_pow_left' h' 2)]
  have capPower : (ENNReal.ofReal (2 * r)) ^ 2 = ENNReal.ofReal (4 * r ^ 2) := by
    rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * r)]
    congr 1
    ring
  rw [← ENNReal.toReal_pow, powers, capPower]

/-- The lower plateau of the actual normalized phase, including infinite
radii without converting them to a spurious finite input. -/
theorem characteristicRadiusPhase_nonpos_of_radius_le {r : ℝ} (hr : 0 < r)
    {ρ : ℝ≥0∞} (small : ρ ≤ ENNReal.ofReal r) : characteristicRadiusPhase r ρ ≤ 0 := by
  have cap : (min ρ (ENNReal.ofReal (2 * r))).toReal ≤ r := by
    simpa only [ENNReal.toReal_ofReal hr.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top ((min_le_left _ _).trans small)
  have nonneg := ENNReal.toReal_nonneg (a := min ρ (ENNReal.ofReal (2 * r)))
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  nlinarith

/-- The upper plateau is exactly one when the original radius is at least2r. -/
theorem characteristicRadiusPhase_eq_one_of_radius_ge {r : ℝ} (hr : 0 < r)
    {ρ : ℝ≥0∞} (large : ENNReal.ofReal (2 * r) ≤ ρ) : characteristicRadiusPhase r ρ = 1 := by
  unfold characteristicRadiusPhase
  rw [min_eq_right large, ENNReal.toReal_ofReal (by positivity)]
  field_simp [hr.ne']
  ring

/-- The spatial unit radius law gives the genuine r⁻¹ phase modulus, with
infinite intrinsic distances and infinite radii retained. -/
theorem characteristicRadiusPhase_spatial_modulus
    {X : Type*} (R : X → ℝ≥0∞) (d : X → X → ℝ≥0∞)
    (sym : ∀ x y, d x y = d y x)
    (spatial : ∀ x y, R x ≤ R y + d x y) {r : ℝ} (hr : 0 < r) (x y : X) :
    edist (characteristicRadiusPhase r (R x)) (characteristicRadiusPhase r (R y)) ≤
      ENNReal.ofReal (4 / (3 * r)) * d x y := by
  have hc : 0 < 4 / (3 * r) := by positivity
  by_cases infinite : d x y = ⊤
  · rw [infinite, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
    exact le_top
  let f (z : X) := (min (R z) (ENNReal.ofReal (2 * r))).toReal
  have nonneg (z : X) : 0 ≤ f z := ENNReal.toReal_nonneg
  have capped (z : X) : f z ≤ 2 * r := by
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right (R z) (ENNReal.ofReal (2 * r)))
  have dist := closedRadius_edist_capped_toReal_le R d sym spatial (2 * r) x y
  rw [edist_dist, ENNReal.ofReal_le_iff_le_toReal infinite, Real.dist_eq] at dist
  change |f x - f y| ≤ (d x y).toReal at dist
  have sum : |f x + f y| ≤ 4 * r := by
    rw [abs_of_nonneg (add_nonneg (nonneg x) (nonneg y))]
    linarith [capped x, capped y]
  have square : |f x ^ 2 - f y ^ 2| ≤ (d x y).toReal * (4 * r) := by
    rw [show f x ^ 2 - f y ^ 2 = (f x - f y) * (f x + f y) by ring, abs_mul]
    exact mul_le_mul dist sum (abs_nonneg _) ENNReal.toReal_nonneg
  have bound : |characteristicRadiusPhase r (R x) - characteristicRadiusPhase r (R y)| ≤
      4 / (3 * r) * (d x y).toReal := by
    change |(f x ^ 2 - r ^ 2) / (3 * r ^ 2) -
      (f y ^ 2 - r ^ 2) / (3 * r ^ 2)| ≤ _
    rw [← sub_div, show f x ^ 2 - r ^ 2 - (f y ^ 2 - r ^ 2) =
      f x ^ 2 - f y ^ 2 by ring, abs_div, abs_of_pos (by positivity : 0 < 3 * r ^ 2)]
    calc
      _ ≤ ((d x y).toReal * (4 * r)) / (3 * r ^ 2) :=
        div_le_div_of_nonneg_right square (by positivity)
      _ = _ := by field_simp [hr.ne']
  rw [edist_dist, Real.dist_eq]
  exact (ENNReal.ofReal_le_ofReal bound).trans_eq (by
    rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_toReal infinite])

/-- The native squared-time inequalities imply the genuine r⁻² modulus
for the normalized phase, without assuming all original radii are finite. -/
theorem characteristicRadiusPhase_time_modulus
    {X : Type*} (time : X → ℝ) (R : X → ℝ≥0∞) {C r : ℝ}
    (hC : 0 ≤ C) (hr : 0 < r)
    (squared : ∀ x y, R x ^ 2 ≤ R y ^ 2 + ENNReal.ofReal (C * |time x - time y|))
    (x y : X) :
    |characteristicRadiusPhase r (R x) - characteristicRadiusPhase r (R y)| ≤
      C / (3 * r ^ 2) * |time x - time y| := by
  have hh := closedRadius_edist_capped_toReal_le (fun z => R z ^ 2)
    (fun z w => ENNReal.ofReal (C * |time z - time w|))
    (fun z w => by rw [abs_sub_comm]) squared (4 * r ^ 2) x y
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hC (abs_nonneg _))] at hh
  rw [← capped_radius_sq r hr (R x), ← capped_radius_sq r hr (R y)] at hh
  unfold characteristicRadiusPhase
  rw [← sub_div, show _ - r ^ 2 - (_ - r ^ 2) =
    (min (R x) (ENNReal.ofReal (2 * r))).toReal ^ 2 -
      (min (R y) (ENNReal.ofReal (2 * r))).toReal ^ 2 by ring,
    abs_div, abs_of_pos (by positivity : 0 < 3 * r ^ 2)]
  calc
    _ ≤ (C * |time x - time y|) / (3 * r ^ 2) :=
      div_le_div_of_nonneg_right hh (by positivity)
    _ = _ := by ring

end RicciFlow.VolumeDichotomy
