/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.TangentialEnergy
import HarmonicMaps.MeasureTheory.Average
import Mathlib.MeasureTheory.Function.Holder
/-!
# Quantitative symmetry of weak maps

The symmetry score is the average of scaled tangential Hilbert--Schmidt energy
and perpendicular radial energy. The definition uses the actual weak differential,
is independent of the orthonormal basis, and is invariant under a.e. changes of
representative on open domains. Positive radii and source-ball containment are
part of the symmetry predicate.

Full radial and perpendicular radial energies differ. Explicit comparisons give
a sufficient directional lower bound with constants `1/4` and `1/6`; this is a
separate corrected interface, not a claim that the manuscript's printed `1/2`
bound has been established.

Source: Chow--Jiang--Naber, `Chapter1.tex`, `d:quant_symmetries:intro`,
`eq: 1.23 11262024`; `Chapter7.tex`, `p:L_Energy_Concentration`, snapshot
`received-2026-10-23`.
-/

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ (Fin n)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- The manuscript symmetry score, using the perpendicular radial direction. -/
def weakSymmetryEnergy (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (L : Submodule ℝ E) (a : E) (r : ℝ) : ℝ :=
  ⨍ y in Metric.ball a r, r ^ 2 * weakTangentialEnergyDensity hu L y +
    ‖weakDifferential hu y (Lᗮ.starProjection (y - a))‖ ^ 2

/-- A positive admissible ball has a k-plane with symmetry score strictly below ε. -/
def IsQuantitativelySymmetric (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (k : ℕ) (ε : ℝ) (a : E) (r : ℝ) : Prop :=
  0 < r ∧ Metric.ball a r ⊆ Ω ∧ ∃ L : Submodule ℝ E,
    Module.finrank ℝ L = k ∧ weakSymmetryEnergy hu L a r < ε

theorem weakSymmetryEnergy_nonneg
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (L : Submodule ℝ E) (a : E) (r : ℝ) :
    0 ≤ weakSymmetryEnergy hu L a r := by
  apply average_nonneg
  intro y
  exact add_nonneg (mul_nonneg (sq_nonneg _) (weakTangentialEnergyDensity_nonneg hu L y))
    (sq_nonneg _)

/-- Strict quantitative symmetry necessarily has positive tolerance. -/
theorem IsQuantitativelySymmetric.tolerance_pos
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    {k : ℕ} {ε : ℝ} {a : E} {r : ℝ} (h : IsQuantitativelySymmetric hu k ε a r) :
    0 < ε := by
  obtain ⟨L, _, hs⟩ := h.2.2
  exact (weakSymmetryEnergy_nonneg hu L a r).trans_lt hs

private theorem integrable_symmetry_integrand
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (L : Submodule ℝ E) (a : E) {r : ℝ} (hball : Metric.ball a r ⊆ Ω) :
    IntegrableOn (fun y => r ^ 2 * weakTangentialEnergyDensity hu L y +
      ‖weakDifferential hu y (Lᗮ.starProjection (y - a))‖ ^ 2) (Metric.ball a r) :=
  (((integrable_weakTangentialEnergyDensity hu L).mono_set hball).const_mul _).add
    (memLp_weakDifferential_apply_linear_sub_on_ball
      hu a hball Lᗮ.starProjection).norm.integrable_sq

/-- The scaled tangential average is one nonnegative summand of the actual
quantitative symmetry score on every source-admissible ball. -/
theorem sq_mul_tangential_average_le_weakSymmetryEnergy
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (L : Submodule ℝ E) (a : E) {R : ℝ} (hball : Metric.ball a R ⊆ Ω) :
    R ^ 2 * (⨍ y in Metric.ball a R, weakTangentialEnergyDensity hu L y) ≤
      weakSymmetryEnergy hu L a R := by
  have hiP : IntegrableOn (fun y =>
      ‖weakDifferential hu y (Lᗮ.starProjection (y - a))‖ ^ 2) (Metric.ball a R) :=
    (memLp_weakDifferential_apply_linear_sub_on_ball hu a hball
      Lᗮ.starProjection).norm.integrable_sq
  have hiT := (integrable_weakTangentialEnergyDensity hu L).mono_set hball
  rw [← average_const_mul]
  exact average_mono_ae (hiT.const_mul _) ((hiT.const_mul _).add hiP)
    (Eventually.of_forall fun y => le_add_of_nonneg_right (sq_nonneg _))

/-- The integral of actual tangential energy on a positive source-admissible ball
is bounded by its symmetry score with the exact volume and radius factor. -/
theorem integral_weakTangentialEnergyDensity_le_weakSymmetryEnergy
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (L : Submodule ℝ E) (a : E) {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball a r ⊆ Ω) :
    (∫ y in Metric.ball a r, weakTangentialEnergyDensity hu L y) ≤
      (volume.real (Metric.ball a r) / r ^ 2) * weakSymmetryEnergy hu L a r := by
  have hV : 0 < volume.real (Metric.ball a r) := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume a hr).ne'
    (measure_ball_lt_top (μ := (volume : Measure E))).ne
  calc
    _ = (volume.real (Metric.ball a r) / r ^ 2) *
        (r ^ 2 * (⨍ y in Metric.ball a r, weakTangentialEnergyDensity hu L y)) := by
      rw [setAverage_eq, smul_eq_mul]
      field_simp [hr.ne', hV.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sq_mul_tangential_average_le_weakSymmetryEnergy hu L a hball)
      (div_nonneg hV.le (sq_nonneg r))

theorem weakSymmetryEnergy_le_tangential_add_radial
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (L : Submodule ℝ E) (a : E) {r : ℝ} (hball : Metric.ball a r ⊆ Ω) :
    weakSymmetryEnergy hu L a r ≤
      3 * r ^ 2 * (⨍ y in Metric.ball a r, weakTangentialEnergyDensity hu L y) +
      2 * (⨍ y in Metric.ball a r, ‖weakDifferential hu y (y - a)‖ ^ 2) := by
  have ht := (integrable_weakTangentialEnergyDensity hu L).mono_set hball
  have hrint : IntegrableOn (fun y => ‖weakDifferential hu y (y - a)‖ ^ 2)
      (Metric.ball a r) := by
    simpa only [ContinuousLinearMap.id_apply] using!
      (memLp_weakDifferential_apply_linear_sub_on_ball
        hu a hball (ContinuousLinearMap.id ℝ E)).norm.integrable_sq
  have he : (⨍ y in Metric.ball a r,
      3 * r ^ 2 * weakTangentialEnergyDensity hu L y + 2 * ‖weakDifferential hu y (y - a)‖ ^ 2) =
      3 * r ^ 2 * (⨍ y in Metric.ball a r, weakTangentialEnergyDensity hu L y) +
        2 * (⨍ y in Metric.ball a r, ‖weakDifferential hu y (y - a)‖ ^ 2) := by
    have hh := average_add (ht.const_mul (3 * r ^ 2)) (hrint.const_mul 2)
    simpa only [Pi.add_apply, average_const_mul] using! hh
  rw [← he]
  apply average_mono_ae (integrable_symmetry_integrand hu L a hball)
    ((ht.const_mul _).add (hrint.const_mul _))
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) measurableSet_ball] with y hy
  have hnorm : ‖y - a‖ ≤ r := (show ‖y - a‖ < r by
    simpa only [Metric.mem_ball, dist_eq_norm] using hy).le
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
    (weakTangentialEnergyDensity_nonneg hu L y)
  have hp := (weakDifferential hu y).norm_apply_starProjection_orthogonal_sq_le L (y - a)
  change _ ≤ 2 * _ + 2 * (weakTangentialEnergyDensity hu L y * ‖y - a‖ ^ 2) at hp
  change r ^ 2 * weakTangentialEnergyDensity hu L y +
    ‖weakDifferential hu y (Lᗮ.starProjection (y - a))‖ ^ 2 ≤
    3 * r ^ 2 * weakTangentialEnergyDensity hu L y + 2 * ‖weakDifferential hu y (y - a)‖ ^ 2
  nlinarith only [hp, hsq]
theorem radial_average_le_two_mul_weakSymmetryEnergy
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (L : Submodule ℝ E) (a : E) {r : ℝ} (hball : Metric.ball a r ⊆ Ω) :
    (⨍ y in Metric.ball a r, ‖weakDifferential hu y (y - a)‖ ^ 2) ≤
      2 * weakSymmetryEnergy hu L a r := by
  have hrint : IntegrableOn (fun y => ‖weakDifferential hu y (y - a)‖ ^ 2)
      (Metric.ball a r) := by
    simpa only [ContinuousLinearMap.id_apply] using!
      (memLp_weakDifferential_apply_linear_sub_on_ball
        hu a hball (ContinuousLinearMap.id ℝ E)).norm.integrable_sq
  unfold weakSymmetryEnergy
  rw [← average_const_mul]
  apply average_mono_ae hrint ((integrable_symmetry_integrand hu L a hball).const_mul 2)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) measurableSet_ball] with y hy
  have hnorm : ‖y - a‖ ≤ r := (show ‖y - a‖ < r by
    simpa only [Metric.mem_ball, dist_eq_norm] using hy).le
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
    (weakTangentialEnergyDensity_nonneg hu L y)
  have hp := (weakDifferential hu y).norm_apply_sq_le_two_mul_projection_energy L (y - a)
  change _ ≤ 2 * (weakTangentialEnergyDensity hu L y * ‖y - a‖ ^ 2 + _) at hp
  change ‖weakDifferential hu y (y - a)‖ ^ 2 ≤
    2 * (r ^ 2 * weakTangentialEnergyDensity hu L y +
      ‖weakDifferential hu y (Lᗮ.starProjection (y - a))‖ ^ 2)
  nlinarith only [hp, hsq]

theorem weakSymmetryEnergy_bot
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (a : E) (r : ℝ) :
    weakSymmetryEnergy hu ⊥ a r =
      ⨍ y in Metric.ball a r, ‖weakDifferential hu y (y - a)‖ ^ 2 := by
  simp [weakSymmetryEnergy, weakTangentialEnergyDensity,
    ContinuousLinearMap.hilbertSchmidtInner, Submodule.starProjection_top]

/-- Zero-dimensional quantitative symmetry is exactly the strict radial-average bound. -/
theorem isQuantitativelySymmetric_zero_iff
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (ε : ℝ) (a : E) (r : ℝ) :
    IsQuantitativelySymmetric hu 0 ε a r ↔ 0 < r ∧ Metric.ball a r ⊆ Ω ∧
      (⨍ y in Metric.ball a r, ‖weakDifferential hu y (y - a)‖ ^ 2) < ε := by
  constructor
  · rintro ⟨hr, hb, L, hL, he⟩
    rw [Submodule.finrank_eq_zero] at hL
    subst L
    exact ⟨hr, hb, by simpa only [weakSymmetryEnergy_bot] using he⟩
  · rintro ⟨hr, hb, he⟩
    exact ⟨hr, hb, ⊥, by simp, by simpa only [weakSymmetryEnergy_bot] using he⟩

theorem tangential_energy_lower_bound_of_not_quantitativelySymmetric
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    {k : ℕ} {ε : ℝ} {a : E} {r : ℝ} (hr : 0 < r) (hball : Metric.ball a r ⊆ Ω)
    (hn : ¬ IsQuantitativelySymmetric hu k ε a r)
    (hrad : (⨍ y in Metric.ball a r, ‖weakDifferential hu y (y - a)‖ ^ 2) ≤ ε / 4)
    (L : Submodule ℝ E) (hL : Module.finrank ℝ L = k) :
    ε / 6 ≤ r ^ 2 * (⨍ y in Metric.ball a r, weakTangentialEnergyDensity hu L y) := by
  have hscore : ε ≤ weakSymmetryEnergy hu L a r :=
    le_of_not_gt fun hlt => hn ⟨hr, hball, L, hL, hlt⟩
  have hbound := weakSymmetryEnergy_le_tangential_add_radial hu L a hball
  linarith
/-- The symmetry score is independent of the weak-map representative. -/
theorem weakSymmetryEnergy_congr_ae (hΩ : IsOpen Ω)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω)
    (huv : u =ᵐ[volume.restrict Ω] v) (L : Submodule ℝ E) (a : E) {r : ℝ}
    (hball : Metric.ball a r ⊆ Ω) :
    weakSymmetryEnergy hu L a r = weakSymmetryEnergy hv L a r := by
  apply average_congr
  have hg := (weakDifferential_ae_eq hΩ hu hv huv).filter_mono
    (ae_mono (Measure.restrict_mono hball le_rfl))
  filter_upwards [hg] with y hy
  simp only [weakTangentialEnergyDensity, hy]

/-- Quantitative symmetry is independent of the weak-map representative. -/
theorem isQuantitativelySymmetric_congr_ae (hΩ : IsOpen Ω)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω)
    (huv : u =ᵐ[volume.restrict Ω] v) (k : ℕ) (ε : ℝ) (a : E) (r : ℝ) :
    IsQuantitativelySymmetric hu k ε a r ↔ IsQuantitativelySymmetric hv k ε a r := by
  constructor
  · rintro ⟨hr, hball, L, hL, hscore⟩
    exact ⟨hr, hball, L, hL, (weakSymmetryEnergy_congr_ae hΩ hu hv huv L a hball) ▸ hscore⟩
  · rintro ⟨hr, hball, L, hL, hscore⟩
    exact ⟨hr, hball, L, hL, (weakSymmetryEnergy_congr_ae hΩ hv hu huv.symm L a hball) ▸ hscore⟩
/-- Integrated tangential/normal splitting for an actual weak differential.
This keeps the affine normal residual, which cannot be discarded. -/
theorem integral_weakDifferential_apply_sq_le_tangential_add_normal
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (P : Submodule ℝ E) (w : E) :
    (∫ y in Ω, ‖weakDifferential hu y w‖ ^ 2) ≤
      2 * ‖w‖ ^ 2 * (∫ y in Ω, weakTangentialEnergyDensity hu P y) +
        2 * ‖Pᗮ.starProjection w‖ ^ 2 * (∫ y in Ω, weakEnergyDensity hu y) := by
  have ht := integrable_weakTangentialEnergyDensity hu P
  have he := integrable_weakEnergyDensity hu
  calc
    _ ≤ ∫ y in Ω, 2 * ‖w‖ ^ 2 * weakTangentialEnergyDensity hu P y +
        2 * ‖Pᗮ.starProjection w‖ ^ 2 * weakEnergyDensity hu y := by
      apply integral_mono_ae (memLp_weakDifferential_apply hu w).norm.integrable_sq
        ((ht.const_mul _).add (he.const_mul _))
      apply Eventually.of_forall
      intro y
      have hp := (weakDifferential hu y).norm_apply_sq_le_two_mul_projection_energy P w
      have hn := norm_weakDifferential_apply_sq_le hu y (Pᗮ.starProjection w)
      change ‖weakDifferential hu y w‖ ^ 2 ≤
        2 * (weakTangentialEnergyDensity hu P y * ‖w‖ ^ 2 +
          ‖weakDifferential hu y (Pᗮ.starProjection w)‖ ^ 2) at hp
      change ‖weakDifferential hu y w‖ ^ 2 ≤
        2 * ‖w‖ ^ 2 * weakTangentialEnergyDensity hu P y +
          2 * ‖Pᗮ.starProjection w‖ ^ 2 * weakEnergyDensity hu y
      nlinarith only [hp, hn]
    _ = _ := by rw [integral_add (ht.const_mul _) (he.const_mul _),
      integral_const_mul, integral_const_mul]


/-- Restricting the witness domain preserves the same extended differential and score. -/
theorem weakSymmetryEnergy_restrict
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω) {U : Set E}
    (hU : IsOpen U) (hUΩ : U ⊆ Ω) (L : Submodule ℝ E) (a : E) (r : ℝ) :
    weakSymmetryEnergy (fun j => MemW1pWitness.restrict hU hUΩ (hu j)) L a r =
      weakSymmetryEnergy hu L a r := by
  simp only [weakSymmetryEnergy, weakTangentialEnergyDensity, weakDifferential_restrict]

end DeGiorgi
end

open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- A comparison of tangential integrals on the same admissible ball yields
an actual full-score comparison. In particular, any minimizing direction
retains symmetry with factor seven. The dimensions may differ. -/
theorem weakSymmetryEnergy_le_seven_mul_of_tangential_integral_le
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (P Q : Submodule ℝ E) (a : E) {r : ℝ} (hball : ball a r ⊆ Ω)
    (hmin : (∫ y in ball a r, weakTangentialEnergyDensity hu P y) ≤
      ∫ y in ball a r, weakTangentialEnergyDensity hu Q y) :
    weakSymmetryEnergy hu P a r ≤ 7 * weakSymmetryEnergy hu Q a r := by
  have haverage : (⨍ y in ball a r, weakTangentialEnergyDensity hu P y) ≤
      ⨍ y in ball a r, weakTangentialEnergyDensity hu Q y := by
    simp only [setAverage_eq, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hmin (inv_nonneg.mpr (measureReal_nonneg))
  have ht := mul_le_mul_of_nonneg_left haverage (sq_nonneg r)
  have hq := sq_mul_tangential_average_le_weakSymmetryEnergy hu Q a hball
  have hr := radial_average_le_two_mul_weakSymmetryEnergy hu Q a hball
  have hp := weakSymmetryEnergy_le_tangential_add_radial hu P a hball
  nlinarith only [ht, hq, hr, hp]

end DeGiorgi
end

open Set Metric MeasureTheory Module
open scoped BigOperators NNReal RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Nonsymmetry and small radial average force energy in every orthonormal
frame, with the actual integration-ball volume and radius normalization. -/
theorem frame_energy_lower_bound_of_not_quantitativelySymmetric
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    {l : ℕ} {ε : ℝ} {a : E} {r : ℝ} (hr : 0 < r) (hball : ball a r ⊆ Ω)
    (hn : ¬ IsQuantitativelySymmetric hu l ε a r)
    (hrad : (⨍ y in ball a r, ‖weakDifferential hu y (y - a)‖ ^ 2) ≤ ε / 4)
    (w : Fin l → E) (hw : Orthonormal ℝ w) :
    ε * volume.real (ball a r) / (6 * r ^ 2) ≤
      ∑ i, ∫ y in ball a r, ‖weakDifferential hu y (w i)‖ ^ 2 := by
  let Q := Submodule.span ℝ (range w)
  have hQ : finrank ℝ Q = l := by
    simpa only [Q, Fintype.card_fin] using finrank_span_eq_card hw.linearIndependent
  have hV : 0 < volume.real (ball a r) := ENNReal.toReal_pos
    (measure_ball_pos volume a hr).ne'
    (measure_ball_lt_top (μ := (volume : Measure E))).ne
  have hlower := tangential_energy_lower_bound_of_not_quantitativelySymmetric
    hu hr hball hn hrad Q hQ
  rw [setAverage_eq, smul_eq_mul] at hlower
  have hh := mul_le_mul_of_nonneg_right hlower hV.le
  have hcancel : (r ^ 2 * ((volume.real (ball a r))⁻¹ *
      (∫ y in ball a r, weakTangentialEnergyDensity hu Q y))) * volume.real (ball a r) =
      r ^ 2 * ∫ y in ball a r, weakTangentialEnergyDensity hu Q y := by
    field_simp
  rw [hcancel] at hh
  have heq := integral_weakTangentialEnergyDensity_span_eq_frame_sum hu a r hball w hw
  change (∫ y in ball a r, weakTangentialEnergyDensity hu Q y) = _ at heq
  rw [heq] at hh
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 6 * r ^ 2)).mpr
  nlinarith only [hh]

end DeGiorgi
end
