/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.SymmetryTransfer
import HarmonicMaps.Analysis.Sobolev.ScaledWeakEnergy

/-!
# Symmetry on a reduced range of radii

Same-plane positive restriction and exclusion of an extra symmetry below a
stopping radius. The radial bound is derived from actual symmetry at four
times that radius and stationarity; it is not an additional certificate.

These are the analytic steps in Chow–Jiang–Naber, Chapter9,
`p:annular_decomp:constructed_all_radii`, working revision2026-10-25-v58.
-/

open MeasureTheory Set Metric
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem reduced_band_transfer_coefficient_nonneg (hd : 0 < d) :
    0 ≤ ((d : ℝ) * (48 * (d : ℝ) + 2) * (16 : ℝ) ^ d *
      ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) /
      ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)))) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hden : 0 < (2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num)
      (neg_neg_of_pos hd'))
  positivity

private theorem reduced_band_normalized_energy
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (x : EuclideanSpace ℝ (Fin d))
    (hball : ball x 1 ⊆ Ω) {c Λ : ℝ} (hc : 0 < c) (hcmax : c ≤ 1 / 4)
    (henergy : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ) :
    c ^ 2 * (⨍ y in ball x (4 * c), weakEnergyDensity hu y) ≤
      Λ / (16 * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  have hh := h.scaled_average_weakEnergyDensity_le_total_energy hΩ x
    (by positivity : 0 < 4 * c) (by linarith only [hcmax] : 4 * c ≤ 1) hball
  simp only [Real.one_rpow, mul_one] at hh
  have hbound := hh.trans (mul_le_mul_of_nonneg_left henergy
    (inv_nonneg.mpr ENNReal.toReal_nonneg))
  calc
    _ = (1 / 16 : ℝ) * ((4 * c) ^ 2 *
        (⨍ y in ball x (4 * c), weakEnergyDensity hu y)) := by ring
    _ ≤ (1 / 16 : ℝ) *
        ((volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ * Λ) :=
      mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- Same-plane restriction on the reduced band has the exact uniform factor
200^d. The containing source ball is retained from actual2c symmetry. -/
theorem IsQuantitativelySymmetric.on_reduced_band
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
    {k : ℕ} {β c r : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hpositive : IsQuantitativelySymmetric hu k β x (2 * c))
    (hrlo : c / 100 < r) (hrhi : r ≤ c) :
    IsQuantitativelySymmetric hu k ((200 : ℝ) ^ d * β) x r := by
  have hc : 0 < c := by linarith only [hpositive.1]
  have hr : 0 < r := (div_pos hc (by norm_num)).trans hrlo
  have hβ : 0 < β := hpositive.tolerance_pos
  obtain ⟨_, hball, P, hP, hs⟩ := hpositive
  have hr2c : r ≤ 2 * c := by linarith only [hrhi, hc]
  have hratio : (2 * c) / r ≤ 200 := by
    apply (div_le_iff₀ hr).mpr
    linarith only [hrlo]
  have hp := pow_le_pow_left₀ (div_nonneg (by positivity) hr.le) hratio d
  refine ⟨hr, (ball_subset_ball hr2c).trans hball, P, hP, ?_⟩
  exact ((weakSymmetryEnergy_le_scale_ratio hu P x hr hr2c hball).trans_lt
    (mul_lt_mul_of_pos_left hs (pow_pos (div_pos (by positivity) hr) d))).trans_le
      (mul_le_mul_of_nonneg_right hp hβ.le)

/-- Endpoint nonsymmetry propagates throughout the reduced band. Positive
k-symmetry on the strict4c ball supplies the radial error; stationarity and
ordinary total energy supply its normalized energy budget. -/
theorem IsDomainStationary.not_isQuantitativelySymmetric_on_reduced_band
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (x : EuclideanSpace ℝ (Fin d))
    {k : ℕ} {β ε c r Λ : ℝ} (hcmax : c ≤ 1 / 4)
    (hball : ball x 1 ⊆ Ω)
    (henergy : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ)
    (hpositive : IsQuantitativelySymmetric hu k β x (4 * c))
    (hendpoint : ¬ IsQuantitativelySymmetric hu (k + 1)
      (((192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1) * ε) x c)
    (hbudget :
      ((d : ℝ) * (48 * (d : ℝ) + 2) * (16 : ℝ) ^ d *
        ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) /
        ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)))) *
        (100 : ℝ) ^ d *
        Real.sqrt (Λ / (16 * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) *
        Real.sqrt (2 * β) ≤ ε)
    (hrlo : c / 100 < r) (hrhi : r ≤ c) :
    ¬ IsQuantitativelySymmetric hu (k + 1) ε x r := by
  intro hsmall
  have hc : 0 < c := by linarith only [hpositive.1]
  have hr : 0 < r := (div_pos hc (by norm_num)).trans hrlo
  obtain ⟨_, h4c, P, _hP, hscore⟩ := hpositive
  have hrad : IsQuantitativelySymmetric hu 0 (2 * β) x (4 * c) := by
    apply (isQuantitativelySymmetric_zero_iff hu (2 * β) x (4 * c)).mpr
    exact ⟨by positivity, h4c,
      (radial_average_le_two_mul_weakSymmetryEnergy hu P x h4c).trans_lt
        (mul_lt_mul_of_pos_left hscore (by norm_num))⟩
  have hnormalized := reduced_band_normalized_energy h hΩ x hball hc hcmax henergy
  let ρ : ℝ := r / c
  have hρ : 0 < ρ := div_pos hr hc
  have hρ1 : ρ ≤ 1 := (div_le_one hc).mpr hrhi
  have hρlo : (1 / 100 : ℝ) ≤ ρ := by
    apply (le_div_iff₀ hc).mpr
    linarith only [hrlo]
  have hρpow : ρ ^ (-(d : ℝ)) ≤ (100 : ℝ) ^ d := by
    rw [Real.rpow_neg hρ.le, Real.rpow_natCast, ← inv_pow]
    apply pow_le_pow_left₀ (inv_nonneg.mpr hρ.le) ?_ d
    have hrecip := (one_div_le hρ (by norm_num : (0 : ℝ) < 100)).mpr hρlo
    simpa only [one_div] using hrecip
  have hbudget' :
      ((d : ℝ) * (48 * (d : ℝ) + 2) * (16 : ℝ) ^ d *
        ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) /
        ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)))) *
        ρ ^ (-(d : ℝ)) *
        Real.sqrt (Λ / (16 * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) *
        Real.sqrt (2 * β) ≤ ε := by
    apply le_trans ?_ hbudget
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hρpow (reduced_band_transfer_coefficient_nonneg hd))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hnew := h.isQuantitativelySymmetric_of_smaller_scale hd hΩ x
    (R := c) (r := ρ)
    (Λ := Λ / (16 * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)))
    (δ := 2 * β) (ε := ε) hc hρ hρ1 hnormalized hrad
    (by convert hsmall using 1; dsimp only [ρ]; field_simp) hbudget'
  exact hendpoint hnew

end DeGiorgi
