/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.Symmetry
/-!
# Quantitative symmetry across scales

A nonnegative radial-energy integral is monotone under restriction, while averages
pick up the exact ball-volume ratio. Symmetry on a larger ball therefore supplies
the full radial bound needed by the corrected tangential-energy lower bound.

Source: Chow--Jiang--Naber, `Chapter7.tex`, proof of `t:L2_subspace`, snapshot
`received-2026-10-23`. For outer radius 10 and inner radius 2, the factor is `2 * 5^d`.
-/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
/-- Larger-ball symmetry controls the full radial average on every smaller ball. -/
theorem IsQuantitativelySymmetric.radial_average_le
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    {k : ℕ} {δ : ℝ} {a : E} {R : ℝ} (h : IsQuantitativelySymmetric hu k δ a R)
    (hΩb : Bornology.IsBounded Ω) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (⨍ y in Metric.ball a r, ‖weakDifferential hu y (y - a)‖ ^ 2) ≤
      2 * (R / r) ^ d * δ := by
  rcases h with ⟨_, hball, L, _, hscore⟩
  have hf : IntegrableOn (fun y => ‖weakDifferential hu y (y - a)‖ ^ 2) Ω :=
    (memLp_weakDifferential_apply_sub hu hΩb a).norm.integrable_sq
  have hscale := average_ball_le_mul_average_ball volume a hr hrR (hf.mono_set hball)
    (Eventually.of_forall fun y => sq_nonneg _)
  rw [finrank_euclideanSpace_fin] at hscale
  have hrad := radial_average_le_two_mul_weakSymmetryEnergy hu L a hball
  have hbound := mul_le_mul_of_nonneg_left (hrad.trans (mul_le_mul_of_nonneg_left hscore.le
    (by norm_num : (0 : ℝ) ≤ 2))) (pow_nonneg (div_nonneg (hr.trans_le hrR).le hr.le) d)
  nlinarith only [hscale, hbound]

/-- Small outer symmetry and inner non-symmetry force tangential energy in every plane. -/
theorem tangential_energy_lower_bound_of_symmetry_on_larger_ball
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    {k : ℕ} {δ ε : ℝ} {a : E} {R r : ℝ}
    (h : IsQuantitativelySymmetric hu k δ a R) (hΩb : Bornology.IsBounded Ω)
    (hr : 0 < r) (hrR : r ≤ R)
    (hn : ¬ IsQuantitativelySymmetric hu (k + 1) ε a r)
    (hδ : 2 * (R / r) ^ d * δ ≤ ε / 4)
    (L : Submodule ℝ E) (hL : Module.finrank ℝ L = k + 1) :
    ε / 6 ≤ r ^ 2 * (⨍ y in Metric.ball a r, weakTangentialEnergyDensity hu L y) :=
  tangential_energy_lower_bound_of_not_quantitativelySymmetric hu hr
    ((Metric.ball_subset_ball hrR).trans h.2.1) hn
    ((h.radial_average_le hΩb hr hrR).trans hδ) L hL
/-- Restricting to a smaller concentric admissible ball retains the actual
plane, with only the exact ball-volume ratio. -/
theorem weakSymmetryEnergy_le_scale_ratio
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (P : Submodule ℝ E) (a : E) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hball : Metric.ball a R ⊆ Ω) :
    weakSymmetryEnergy hu P a r ≤ (R / r) ^ d * weakSymmetryEnergy hu P a R := by
  have hsub : Metric.ball a r ⊆ Metric.ball a R := Metric.ball_subset_ball hrR
  have ht := (integrable_weakTangentialEnergyDensity hu P).mono_set hball
  have hp : IntegrableOn (fun y => ‖weakDifferential hu y
      (Pᗮ.starProjection (y - a))‖ ^ 2) (Metric.ball a R) :=
    (memLp_weakDifferential_apply_linear_sub_on_ball
    hu a hball Pᗮ.starProjection).norm.integrable_sq
  have hsquare : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr.le hrR 2
  have hi : weakSymmetryEnergy hu P a r ≤
      ⨍ y in Metric.ball a r, R ^ 2 * weakTangentialEnergyDensity hu P y +
        ‖weakDifferential hu y (Pᗮ.starProjection (y - a))‖ ^ 2 := by
    apply average_mono_ae
      (((ht.mono_set hsub).const_mul (r ^ 2)).add (hp.mono_set hsub))
      (((ht.mono_set hsub).const_mul (R ^ 2)).add (hp.mono_set hsub))
    exact Eventually.of_forall fun y => add_le_add
      (mul_le_mul_of_nonneg_right hsquare (weakTangentialEnergyDensity_nonneg hu P y)) le_rfl
  have ha := average_ball_le_mul_average_ball volume a hr hrR
    ((ht.const_mul (R ^ 2)).add hp)
    (Eventually.of_forall fun y => add_nonneg
      (mul_nonneg (sq_nonneg R) (weakTangentialEnergyDensity_nonneg hu P y)) (sq_nonneg _))
  rw [finrank_euclideanSpace_fin] at ha
  exact hi.trans ha

end DeGiorgi
