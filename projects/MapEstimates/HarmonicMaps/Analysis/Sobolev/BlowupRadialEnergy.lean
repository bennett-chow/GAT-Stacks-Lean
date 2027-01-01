/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.EnergyDensityLimit
import HarmonicMaps.Analysis.Sobolev.EnergyScaling

/-!
# Vanishing radial energy of actual blow-ups

The affine weak chain rule identifies the radial derivative of u(b+r·) with
Du(b+rx)(rx). The Jacobian then converts the normalized source radial moment
into the radial energy of the actual blow-up on each fixed ball.
-/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Exact scaling of the actual radial weak-derivative energy. -/
theorem integral_radial_weakEnergy_blowup
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (b : E) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    (∫ x in Metric.ball (0 : E) R,
      ‖weakDifferential (fun a => (hu a).compAddSmul b hr.ne') x x‖ ^ 2) =
      r ^ (-(d : ℝ)) * ∫ y in Metric.ball b (r * R),
        ‖weakDifferential hu y (y - b)‖ ^ 2 := by
  have hp (x : E) : weakDifferential (fun a => (hu a).compAddSmul b hr.ne') x x =
      weakDifferential hu (b + r • x) (b + r • x - b) := by
    rw [weakDifferential_compAddSmul, add_sub_cancel_left, map_smul, smul_apply]
  simp_rw [hp]
  have hpre : (fun x : E => b + r • x) ⁻¹' Metric.ball b (r * R) = Metric.ball 0 R := by
    simpa only [smul_zero, add_zero] using Metric.preimage_add_smul_ball b (0 : E) hr R
  rw [← hpre, integral_comp_add_smul volume
    (fun y => ‖weakDifferential hu y (y - b)‖ ^ 2) b hr.ne',
    finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos hr d)),
    Real.rpow_neg hr.le, Real.rpow_natCast]

/-- The radial weak-derivative energy of stationary blow-ups tends to zero
on every fixed ball, without assuming stationarity of a limiting map. -/
theorem IsDomainStationary.tendsto_radial_weakEnergy_blowup_zero
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 2 ≤ d) (hΩ : MeasurableSet Ω)
    (b : E) {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.ball b ρ ⊆ Ω)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hlim : Tendsto r atTop (𝓝 0))
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun i => ∫ x in Metric.ball (0 : E) R,
      ‖weakDifferential (fun a => (hu a).compAddSmul b (hr i).ne') x x‖ ^ 2)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun i => r i * R) atTop (𝓝 0) := by
    simpa only [zero_mul] using hlim.mul_const R
  have hlocal := h.restrict hΩ Metric.isOpen_ball hball
  have hz := hlocal.tendsto_scaled_radial_energy_zero hd measurableSet_ball
    Metric.isBounded_ball b hρ (Subset.refl _)
    (fun i => mul_pos (hr i) hR) ht
  have hc : R ^ (d : ℝ) * R ^ (-(d : ℝ)) = 1 := by
    rw [← Real.rpow_add hR]
    norm_num
  have heq (i : ℕ) :
      (∫ x in Metric.ball (0 : E) R,
        ‖weakDifferential (fun a => (hu a).compAddSmul b (hr i).ne') x x‖ ^ 2) =
      R ^ (d : ℝ) * ((r i * R) ^ (-(d : ℝ)) *
        ∫ x in Metric.ball b (r i * R), ‖weakDifferential hu x (x - b)‖ ^ 2) := by
    rw [integral_radial_weakEnergy_blowup hu b (hr i), Real.mul_rpow (hr i).le hR.le]
    calc
      _ = (R ^ (d : ℝ) * R ^ (-(d : ℝ))) *
          (r i ^ (-(d : ℝ)) * ∫ x in Metric.ball b (r i * R),
            ‖weakDifferential hu x (x - b)‖ ^ 2) := by rw [hc, one_mul]
      _ = _ := by ring
  simpa only [weakDifferential_restrict, ← heq, mul_zero] using hz.const_mul (R ^ (d : ℝ))
end DeGiorgi
