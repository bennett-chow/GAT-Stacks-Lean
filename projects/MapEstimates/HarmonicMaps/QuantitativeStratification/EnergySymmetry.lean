/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.Symmetry
import HarmonicMaps.Analysis.Sobolev.EnergyDrop
import HarmonicMaps.Analysis.Sobolev.RegularizedEnergyCenter
/-!
# Energy pinching implies approximate radial symmetry

The exact regularized energy-drop estimate controls the actual averaged radial
score, including the unit-ball volume. Strict approximate symmetry follows from
strict pinching. No compactness or target harmonic-map equation is used.

Source: Chow--Jiang--Naber, `Chapter4.tex`, `c:pinching_implies_0_symmetric` and
`t:quantitative_differentiation`, snapshot `received-2026-10-23`.
-/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- The exact dimensional constant converting a doubling drop to an averaged radial score. -/
def radialSymmetryConstant (d : ℕ) : ℝ :=
  (d : ℝ) / (4 * (1 - (2 : ℝ) ^ (-(d : ℝ))) *
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))

theorem radialSymmetryConstant_pos {d : ℕ} (hd : 0 < d) :
    0 < radialSymmetryConstant d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : (2 : ℝ) ^ (-(d : ℝ)) < 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num : (1 : ℝ) < 2) (neg_neg_of_pos hd')
  have hV : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 (by norm_num : (0 : ℝ) < 1)).ne'
    (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ne
  exact div_pos hd' (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hp)) hV)

/-- Any positive-width regularized energy window controls the radial average on its inner ball. -/
theorem IsDomainStationary.radial_average_le_regularizedDirichletEnergy_sub
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) {s r : ℝ} (hs : 0 < s) (hsr : s < r) (hball : Metric.ball a r ⊆ Ω) :
    (⨍ y in Metric.ball a s, ‖weakDifferential hu y (y - a)‖ ^ 2) ≤
      ((d : ℝ) / (4 * (s ^ (-(d : ℝ)) - r ^ (-(d : ℝ))) *
        volume.real (Metric.ball a s))) *
      (regularizedDirichletEnergy hu a r - regularizedDirichletEnergy hu a s) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : 0 < s ^ (-(d : ℝ)) - r ^ (-(d : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_neg hs hsr (neg_neg_of_pos hd'))
  have hV : 0 < volume.real (Metric.ball a s) := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume a hs).ne'
    (measure_ball_lt_top (μ := (volume : Measure E))).ne
  have hc : 0 < 4 / (d : ℝ) * (s ^ (-(d : ℝ)) - r ^ (-(d : ℝ))) := by positivity
  have hh : (∫ y in Metric.ball a s, ‖weakDifferential hu y (y - a)‖ ^ 2) ≤
      (regularizedDirichletEnergy hu a r - regularizedDirichletEnergy hu a s) /
      (4 / (d : ℝ) * (s ^ (-(d : ℝ)) - r ^ (-(d : ℝ)))) := by
    apply (le_div_iff₀ hc).mpr
    simpa only [mul_comm] using
      h.radial_energy_le_regularizedDirichletEnergy_sub hd hΩ hΩb a hs hsr.le hball
  rw [setAverage_eq]
  apply (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hV.le)).trans_eq
  field_simp [hd'.ne', hp.ne', hV.ne']

/-- A regularized doubling energy drop controls the full radial average. -/
theorem IsDomainStationary.radial_average_le_energyDrop
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) {r : ℝ} (hr : 0 < r) (hball : Metric.ball a (2 * r) ⊆ Ω) :
    (⨍ y in Metric.ball a r, ‖weakDifferential hu y (y - a)‖ ^ 2) ≤
      radialSymmetryConstant d * (regularizedDirichletEnergy hu a (2 * r) -
        regularizedDirichletEnergy hu a r) := by
  have hh := mul_le_mul_of_nonneg_left
    (h.radial_energy_le_regularizedDirichletEnergy_sub hd hΩ hΩb a hr
      (by linarith : r ≤ 2 * r) hball) (radialSymmetryConstant_pos hd).le
  have hV : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 (by norm_num : (0 : ℝ) < 1)).ne'
    (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ne
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : (2 : ℝ) ^ (-(d : ℝ)) < 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num : (1 : ℝ) < 2) (neg_neg_of_pos hd')
  have hv : volume.real (Metric.ball a r) =
      r ^ d * volume.real (Metric.ball (0 : E) 1) := by
    simp only [measureReal_def, Measure.addHaar_ball_of_pos volume a hr,
      ENNReal.toReal_mul, finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (pow_nonneg hr.le d)]
  have hc : radialSymmetryConstant d *
      (4 / (d : ℝ) * (r ^ (-(d : ℝ)) - (2 * r) ^ (-(d : ℝ)))) =
      (r ^ d * volume.real (Metric.ball (0 : E) 1))⁻¹ := by
    unfold radialSymmetryConstant
    simp only [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le,
      Real.rpow_neg hr.le, Real.rpow_natCast]
    field_simp [hr.ne', hd'.ne', hV.ne', (sub_pos.mpr hp).ne']
    exact div_self (sub_pos.mpr hp).ne'
  rw [setAverage_eq, hv]
  rw [← mul_assoc, hc] at hh
  exact hh

/-- The initial unit-scale radial score is controlled directly by the total energy. -/
theorem radial_average_unit_le_total_energy
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (a : E) (hball : Metric.ball a 1 ⊆ Ω) :
    (⨍ y in Metric.ball a 1, ‖weakDifferential hu y (y - a)‖ ^ 2) ≤
      (volume.real (Metric.ball (0 : E) 1))⁻¹ * ∫ y in Ω, weakEnergyDensity hu y := by
  rw [setAverage_eq, Measure.addHaar_real_ball_center]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ENNReal.toReal_nonneg)
  calc
    _ ≤ ∫ y in Metric.ball a 1, weakEnergyDensity hu y := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _)
        ((integrable_weakEnergyDensity hu).mono_set hball)
      filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) measurableSet_ball] with y hy
      have hn : ‖y - a‖ ≤ 1 := (show ‖y - a‖ < 1 by
        simpa only [Metric.mem_ball, dist_eq_norm] using hy).le
      exact (norm_weakDifferential_apply_sq_le hu y (y - a)).trans
        (mul_le_of_le_one_right (weakEnergyDensity_nonneg hu y)
          (by simpa using pow_le_pow_left₀ (norm_nonneg _) hn 2))
    _ ≤ _ := setIntegral_mono_set (integrable_weakEnergyDensity hu)
      (Eventually.of_forall fun y => weakEnergyDensity_nonneg hu y)
      (Eventually.of_forall fun y hy => hball hy)

/-- Strict regularized pinching gives the book's actual zero-dimensional symmetry predicate. -/
theorem IsDomainStationary.isQuantitativelySymmetric_zero_of_energyDrop_lt
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) {r ε : ℝ} (hr : 0 < r) (hball : Metric.ball a (2 * r) ⊆ Ω)
    (hdrop : radialSymmetryConstant d * (regularizedDirichletEnergy hu a (2 * r) -
      regularizedDirichletEnergy hu a r) < ε) :
    IsQuantitativelySymmetric hu 0 ε a r := by
  rw [isQuantitativelySymmetric_zero_iff]
  exact ⟨hr, (Metric.ball_subset_ball (by linarith : r ≤ 2 * r)).trans hball,
    (h.radial_average_le_energyDrop hd hΩ hΩb a hr hball).trans_lt hdrop⟩
/-- An actual outer symmetry score controls the regularized drop down to any
positive inner radius, with the exact dimension and radius ratio. -/
theorem IsDomainStationary.regularizedDirichletEnergy_sub_le_symmetry
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (L : Submodule ℝ E) (a : E) {r q δ : ℝ} (hr : 0 < r) (hrq : r ≤ q)
    (hball : Metric.ball a q ⊆ Ω) (hsym : weakSymmetryEnergy hu L a q ≤ δ) :
    regularizedDirichletEnergy hu a q - regularizedDirichletEnergy hu a r ≤
      (8 * volume.real (Metric.ball (0 : E) 1) / (d : ℝ)) *
        ((q / r) ^ d - 1) * δ := by
  have hq : 0 < q := hr.trans_le hrq
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hV : 0 < volume.real (Metric.ball a q) := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume a hq).ne'
    (measure_ball_lt_top (μ := (volume : Measure E))).ne
  have hav := (radial_average_le_two_mul_weakSymmetryEnergy hu L a hball).trans
    (mul_le_mul_of_nonneg_left hsym (by norm_num))
  rw [setAverage_eq, smul_eq_mul] at hav
  have hI : (∫ y in Metric.ball a q, ‖weakDifferential hu y (y - a)‖ ^ 2) ≤
      volume.real (Metric.ball a q) * (2 * δ) := by
    have hh := mul_le_mul_of_nonneg_left hav hV.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul] using hh
  have hc : 0 ≤ 4 / (d : ℝ) * (r ^ (-(d : ℝ)) - q ^ (-(d : ℝ))) := by
    apply mul_nonneg (by positivity)
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hr hrq
      (neg_nonpos.mpr hd'.le))
  have hv : volume.real (Metric.ball a q) =
      q ^ d * volume.real (Metric.ball (0 : E) 1) := by
    simp only [measureReal_def, Measure.addHaar_ball_of_pos volume a hq,
      ENNReal.toReal_mul, finrank_euclideanSpace_fin,
      ENNReal.toReal_ofReal (pow_nonneg hq.le d)]
  apply (h.regularizedDirichletEnergy_sub_le_radial_energy hd hΩ hΩb a hr hrq
    hball).trans ((mul_le_mul_of_nonneg_left hI hc).trans_eq ?_)
  rw [hv, Real.rpow_neg hr.le, Real.rpow_neg hq.le,
    Real.rpow_natCast, Real.rpow_natCast, div_pow]
  field_simp [hr.ne', hq.ne', hd'.ne']
  ring

end DeGiorgi
