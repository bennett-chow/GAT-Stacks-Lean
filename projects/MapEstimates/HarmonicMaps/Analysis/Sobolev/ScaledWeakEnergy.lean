/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.ClassicalEnergy
import HarmonicMaps.MeasureTheory.Average

/-!
# Scaled weak-energy averages from stationary monotonicity

Classical energy monotonicity controls the actual scaled ball average by
the total energy. The physical B2 corollary retains its original B4 source
window, without a lower bound by an outer energy supremum.

Source: Chow--Jiang--Naber, working v48, Chapter9.tex, positive-symmetry proof.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem scaled_average_weakEnergyDensity_eq
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (x : E) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * (⨍ y in ball x r, weakEnergyDensity hu y) =
      (volume.real (ball (0 : E) 1))⁻¹ * scaledDirichletEnergy hu x r := by
  have hvol : volume.real (ball x r) = r ^ d * volume.real (ball (0 : E) 1) := by
    simp only [measureReal_def, Measure.addHaar_ball_of_pos volume x hr,
      ENNReal.toReal_mul, finrank_euclideanSpace_fin,
      ENNReal.toReal_ofReal (pow_nonneg hr.le d)]
  rw [setAverage_eq, hvol, scaledDirichletEnergy, Real.rpow_sub hr,
    Real.rpow_two, Real.rpow_natCast]
  simp only [smul_eq_mul, mul_inv_rev]
  ring

/-- Stationary ordinary-energy monotonicity bounds the actual scaled average
by total energy at any source-admissible outer radius. -/
theorem IsDomainStationary.scaled_average_weakEnergyDensity_le_total_energy
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (x : E) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hball : ball x R ⊆ Ω) :
    r ^ 2 * (⨍ y in ball x r, weakEnergyDensity hu y) ≤
      (volume.real (ball (0 : E) 1))⁻¹ * R ^ (2 - (d : ℝ)) *
        (∫ y in Ω, weakEnergyDensity hu y) := by
  have hR : 0 < R := hr.trans_le hrR
  have hmono := h.monotoneOn_scaledDirichletEnergy hΩ x hball
    (show r ∈ Ioc (0 : ℝ) R from ⟨hr, hrR⟩)
    (show R ∈ Ioc (0 : ℝ) R from ⟨hR, le_rfl⟩) hrR
  have hi := setIntegral_mono_set (integrable_weakEnergyDensity hu)
    (Eventually.of_forall (weakEnergyDensity_nonneg hu)) (Eventually.of_forall hball)
  have htotal : scaledDirichletEnergy hu x R ≤
      R ^ (2 - (d : ℝ)) * (∫ y in Ω, weakEnergyDensity hu y) :=
    mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hR.le _)
  rw [scaled_average_weakEnergyDensity_eq hu x hr]
  exact (mul_le_mul_of_nonneg_left (hmono.trans htotal)
    (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans_eq (by
      simp only [measureReal_def]
      ring)

/-- At physical centers B2 and radii at most two, the same B4 source window
suffices. The total-energy hypothesis may be the book's energy on B20. -/
theorem IsDomainStationary.scaled_average_weakEnergyDensity_le_on_ball_two
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (h4 : ball (0 : E) 4 ⊆ Ω)
    {x : E} (hx : x ∈ ball (0 : E) 2)
    {r Λ : ℝ} (hr : 0 < r) (hr2 : r ≤ 2)
    (henergy : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ) :
    r ^ 2 * (⨍ y in ball x r, weakEnergyDensity hu y) ≤
      (4 / ((2 : ℝ) ^ d * volume.real (ball (0 : E) 1))) * Λ := by
  have hx2 : ball x 2 ⊆ Ω := by
    apply Set.Subset.trans ?_ h4
    apply ball_subset_ball'
    have hnorm : dist x 0 < 2 := hx
    linarith only [hnorm]
  have hh := h.scaled_average_weakEnergyDensity_le_total_energy hΩ x hr hr2 hx2
  have hcoeff : (volume.real (ball (0 : E) 1))⁻¹ * (2 : ℝ) ^ (2 - (d : ℝ)) =
      4 / ((2 : ℝ) ^ d * volume.real (ball (0 : E) 1)) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_two,
      Real.rpow_natCast]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hcoeff] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left henergy (by positivity))

end DeGiorgi
