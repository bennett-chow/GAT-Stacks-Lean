/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.Symmetry
import HarmonicMaps.QuantitativeStratification.AnnularStopping
import HarmonicMaps.QuantitativeStratification.SymmetryRadiusContinuity

import HarmonicMaps.QuantitativeStratification.SymmetryAffineCenter

import HarmonicMaps.Analysis.Sobolev.ScaledWeakEnergy

/-!
# Symmetry scores under containment and stopping endpoints

Chow--Jiang--Naber, working book v46, Chapter9,
`l:annular_decomp:subcap_nonsymmetry`. A contained-ball score estimate gives
strict-query higher nonsymmetry; continuity of a fixed-plane score then includes
the positive lower endpoint. No good-radius witness at the infimum is assumed.

The canonical-prefix center-transfer lemmas correspond to working v88,
Chapter9, `l:annular_decomp:canonical_prefix_harmonic`.
-/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- A contained ball controls the score for the same plane by the original
score and the full radial average at the new center. Both scale factors are
retained, so half-radius transfers do not lose an additional factor four. -/
theorem weakSymmetryEnergy_le_of_ball_subset
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (L : Submodule ℝ E) {a z : E} {r R : ℝ} (hr : 0 < r)
    (hball : Metric.ball a R ⊆ Ω) (hcontain : Metric.ball z r ⊆ Metric.ball a R) :
    weakSymmetryEnergy hu L z r ≤
      3 * (r / R) ^ 2 * (R / r) ^ d * weakSymmetryEnergy hu L a R +
        2 * (⨍ y in Metric.ball z r, ‖weakDifferential hu y (y - z)‖ ^ 2) := by
  have hR : 0 < R := (dist_nonneg : 0 ≤ dist z a).trans_lt
    (hcontain (Metric.mem_ball_self hr))
  have hav := average_ball_le_mul_average_ball_of_subset volume z a hr hcontain
    ((integrable_weakTangentialEnergyDensity hu L).mono_set hball)
    (Eventually.of_forall (weakTangentialEnergyDensity_nonneg hu L))
  rw [finrank_euclideanSpace_fin] at hav
  have houter := sq_mul_tangential_average_le_weakSymmetryEnergy hu L a hball
  have ht : r ^ 2 * (⨍ y in Metric.ball z r, weakTangentialEnergyDensity hu L y) ≤
      (r / R) ^ 2 * (R / r) ^ d * weakSymmetryEnergy hu L a R := by
    calc
      _ ≤ r ^ 2 * ((R / r) ^ d *
          (⨍ y in Metric.ball a R, weakTangentialEnergyDensity hu L y)) :=
        mul_le_mul_of_nonneg_left hav (sq_nonneg r)
      _ = (r / R) ^ 2 * (R / r) ^ d *
          (R ^ 2 * (⨍ y in Metric.ball a R, weakTangentialEnergyDensity hu L y)) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left houter
        (mul_nonneg (sq_nonneg _) (pow_nonneg (div_nonneg hR.le hr.le) d))
  have hs := weakSymmetryEnergy_le_tangential_add_radial hu L z (hcontain.trans hball)
  nlinarith only [ht, hs]

/-- Failure of one additional symmetry direction transfers from a contained
half-radius ball. The small symmetry input supplies the radial bound there. -/
theorem not_isQuantitativelySymmetric_of_half_ball
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
    {k : ℕ} {δ ε r : ℝ} {x z : E} (hε : 0 < ε)
    (hcontain : Metric.ball z (r / 2) ⊆ Metric.ball x r)
    (hlocal : IsQuantitativelySymmetric hu k δ z (r / 2))
    (hn : ¬ IsQuantitativelySymmetric hu (k + 1) ((2 : ℝ) ^ (d + 1) * ε) z (r / 2))
    (hsmall : δ ≤ ε / 4) :
    ¬ IsQuantitativelySymmetric hu (k + 1) ε x r := by
  rintro ⟨hr, hball, P, hP, hscore⟩
  obtain ⟨Q, _, hQ⟩ := hlocal.2.2
  have hrad := (radial_average_le_two_mul_weakSymmetryEnergy hu Q z hlocal.2.1).trans
    (mul_le_mul_of_nonneg_left hQ.le (by norm_num))
  have hs := weakSymmetryEnergy_le_of_ball_subset hu P (by positivity : 0 < r / 2)
    hball hcontain
  have hratio : (r / 2) / r = (1 / 2 : ℝ) := by field_simp
  have hratio' : r / (r / 2) = (2 : ℝ) := by field_simp
  rw [hratio, hratio'] at hs
  have hfac : 0 ≤ 3 * ((1 : ℝ) / 2) ^ 2 * (2 : ℝ) ^ d := by positivity
  have hT := mul_le_mul_of_nonneg_left hscore.le hfac
  have hpow : 1 ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hεpow := mul_le_mul_of_nonneg_right hpow hε.le
  apply hn
  refine ⟨by positivity, hlocal.2.1, P, hP, ?_⟩
  rw [pow_succ]
  nlinarith only [hs, hrad, hT, hsmall, hεpow, hε]


/-- The actual stopping construction excludes one extra symmetry direction
at every query below the cap, including the lower endpoint. Continuity of a
hypothetical strict score gives a larger query with a genuine strict witness.
No witness is asserted to attain the stopping infimum. -/
theorem IsDomainStationary.not_isQuantitativelySymmetric_of_stoppingRadius_le
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {D : Set E} {k : ℕ} {δ ε Λ R r : ℝ} {x : E}
    (hD : ∀ z ∈ D, Metric.ball z R ⊆ Ω) (hball : Metric.ball x R ⊆ Ω)
    (hε : 0 < ε) (hsmall : δ ≤ ε / 4) (hrR : r < R)
    (hcr : annularStoppingRadius hu D k δ ((2 : ℝ) ^ (d + 1) * ε) Λ R x ≤ r) :
    ¬ IsQuantitativelySymmetric hu (k + 1) ε x r := by
  intro hsym
  obtain ⟨q, hq, hsymq⟩ := hsym.exists_larger_radius hrR hball
  obtain ⟨z, hz, hzx, hwindow, _⟩ := h.exists_annular_witness_of_stoppingRadius_lt
    hΩ hΩb hD k δ ((2 : ℝ) ^ (d + 1) * ε) Λ (hcr.trans_lt hq.1) hq.2.le
  have hq0 : 0 < q := hsymq.1
  have hzball : Metric.ball z (q / 2) ⊆ Ω :=
    (Metric.ball_subset_ball (show q / 2 ≤ R by linarith only [hq.2, hq0])).trans (hD z hz)
  have hcontain : Metric.ball z (q / 2) ⊆ Metric.ball x q := by
    intro y hy
    have hyz : dist y z < q / 2 := hy
    have hh := (dist_triangle y z x).trans_lt (add_lt_add hyz hzx)
    exact (show dist y x < q by linarith)
  exact not_isQuantitativelySymmetric_of_half_ball hε hcontain
    (hwindow (q / 2) le_rfl hzball).1 (hwindow (q / 2) le_rfl hzball).2 hsmall hsymq

open Metric

/-- Actual positive symmetry on the containing double-radius ball transfers
to a nearby center. Stationarity derives the energy error from total source
energy; neither a lower mass nor a prescribed target symmetry is assumed. -/
theorem IsDomainStationary.isQuantitativelySymmetric_near_center
    {hu : ∀ j, MemW1pWitness 2 (fun z => u z j) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) {x y : E} {k : ℕ} {r δ κ Λ : ℝ}
    (hr : 0 < r) (hr2 : r ≤ 2) (hκ1 : κ ≤ 1)
    (hdist : dist y x ≤ κ * r) (hyball : ball y 2 ⊆ Ω)
    (henergy : (∫ z in Ω, weakEnergyDensity hu z) ≤ Λ)
    (hsym : IsQuantitativelySymmetric hu k δ x (2 * r)) :
    IsQuantitativelySymmetric hu k
      (3 * (2 : ℝ) ^ d * δ + 2 * κ ^ 2 *
        ((volume.real (ball (0 : E) 1))⁻¹ * (2 : ℝ) ^ (2 - (d : ℝ)) * Λ)) y r := by
  obtain ⟨_, houter, P, hP, hscore⟩ := hsym
  have hδ : 0 < δ := (weakSymmetryEnergy_nonneg hu P x (2 * r)).trans_lt hscore
  have hcontain : ball y r ⊆ ball x (2 * r) := by
    apply ball_subset_ball'
    have hh := mul_le_mul_of_nonneg_right hκ1 hr.le
    linarith only [hdist, hh]
  have hoff : infDist y (AffineSubspace.mk' x P : Set E) ≤ κ * r :=
    (infDist_le_dist_of_mem (AffineSubspace.self_mem_mk' x P)).trans hdist
  have hscaled := h.scaled_average_weakEnergyDensity_le_total_energy hΩ y hr hr2 hyball
  have hscaled' := hscaled.trans (mul_le_mul_of_nonneg_left henergy
    (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (Real.rpow_nonneg (by norm_num) _)))
  have hscore' := weakSymmetryEnergy_le_of_affine_offset_and_scaled_energy hu P hr
    houter hcontain (le_refl (weakSymmetryEnergy hu P x (2 * r))) hoff hscaled'
  have hrat : r / (2 * r) = (1 / 2 : ℝ) :=
    (div_eq_iff (mul_ne_zero (by norm_num) hr.ne')).mpr (by ring)
  have hrat' : (2 * r) / r = (2 : ℝ) :=
    (div_eq_iff hr.ne').mpr (by ring)
  rw [hrat, hrat'] at hscore'
  have hp : 0 < (2 : ℝ) ^ d := by positivity
  have hscoremul := mul_lt_mul_of_pos_left hscore
    (show 0 < ((1 / 2 : ℝ) ^ 2 + 2) * (2 : ℝ) ^ d by positivity)
  refine ⟨hr, hcontain.trans houter, P, hP, ?_⟩
  have hstrict : ((1 / 2 : ℝ) ^ 2 + 2) * (2 : ℝ) ^ d * δ <
      3 * (2 : ℝ) ^ d * δ := by nlinarith only [mul_pos hp hδ]
  linarith only [hscore', hscoremul, hstrict]

/-- The old center supplies the small radial score needed by the actual
half-ball nonsymmetry theorem. The loss 2^(d+1) is explicit. -/
theorem not_isQuantitativelySymmetric_near_center
    {hu : ∀ j, MemW1pWitness 2 (fun z => u z j) Ω}
    {x y : E} {k : ℕ} {r δ ε : ℝ} (hε : 0 < ε)
    (hdist : dist x y ≤ r)
    (hsym : IsQuantitativelySymmetric hu k δ x r)
    (hn : ¬ IsQuantitativelySymmetric hu (k + 1) ((2 : ℝ) ^ (d + 1) * ε) x r)
    (hsmall : δ ≤ ε / 4) :
    ¬ IsQuantitativelySymmetric hu (k + 1) ε y (2 * r) := by
  have hcontain : ball x ((2 * r) / 2) ⊆ ball y (2 * r) := by
    apply ball_subset_ball'
    linarith only [hdist]
  have hhalf : (2 * r) / 2 = r := by ring
  have hsym' : IsQuantitativelySymmetric hu k δ x ((2 * r) / 2) := by
    rw [hhalf]
    exact hsym
  have hn' : ¬ IsQuantitativelySymmetric hu (k + 1)
      ((2 : ℝ) ^ (d + 1) * ε) x ((2 * r) / 2) := by
    rw [hhalf]
    exact hn
  exact not_isQuantitativelySymmetric_of_half_ball hε hcontain hsym' hn' hsmall


end DeGiorgi
