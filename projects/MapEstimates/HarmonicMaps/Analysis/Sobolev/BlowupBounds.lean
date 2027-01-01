/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.EnergyScaling

/-!
# Actual stationary blow-up bounds

The classical monotonicity formula and exact scaling give the local energy
budget needed for blow-up compactness. The bound is independent of the blow-up
radius once the rescaled ball lies inside one fixed source ball.
-/
open MeasureTheory Set
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- The actual blow-up energy on B_R is controlled by one fixed admissible
source-scale energy, uniformly in the positive blow-up radius. -/
theorem IsDomainStationary.integral_weakEnergyDensity_blowup_le
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (b : E) {ρ r R : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball b ρ ⊆ Ω) (hr : 0 < r) (hR : 0 < R) (hrR : r * R ≤ ρ) :
    (∫ x in Metric.ball (0 : E) R,
      weakEnergyDensity (fun a => (hu a).compAddSmul b hr.ne') x) ≤
      R ^ ((d : ℝ) - 2) * scaledDirichletEnergy hu b ρ := by
  have hmono := h.monotoneOn_scaledDirichletEnergy hΩ b hball
    ⟨mul_pos hr hR, hrR⟩ ⟨hρ, le_rfl⟩ hrR
  have hs := scaledDirichletEnergy_compAddSmul hu b (0 : E) hr hR
  simp only [smul_zero, add_zero] at hs
  have hc : R ^ ((d : ℝ) - 2) * R ^ (2 - (d : ℝ)) = 1 := by
    rw [← Real.rpow_add hR]
    norm_num
  calc
    _ = R ^ ((d : ℝ) - 2) *
        scaledDirichletEnergy (fun a => (hu a).compAddSmul b hr.ne') 0 R := by
      unfold scaledDirichletEnergy
      rw [← mul_assoc, hc, one_mul]
    _ = R ^ ((d : ℝ) - 2) * scaledDirichletEnergy hu b (r * R) := by rw [hs]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hR.le _)

/-- Admissibility of the source ball gives the actual inverse-image domain
needed by the Sobolev chain rule. -/
theorem ball_subset_blowup_domain
    (b : E) {ρ r R : ℝ} (hball : Metric.ball b ρ ⊆ Ω)
    (hr : 0 < r) (hrR : r * R ≤ ρ) :
    Metric.ball (0 : E) R ⊆ (fun x => b + r • x) ⁻¹' Ω := by
  intro x hx
  apply hball
  have hn : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hr.le]
  exact (mul_lt_mul_of_pos_left hn hr).trans_le hrR
end DeGiorgi

end

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace DeGiorgi

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 1))}
  {u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin n)}

/-- Exact one-dimensional energy scaling on a positive ball. -/
theorem integral_weakEnergyDensity_blowup_eq_mul_of_dimension_one
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (b : EuclideanSpace ℝ (Fin 1)) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R,
      weakEnergyDensity (fun a => (hu a).compAddSmul b hr.ne') x) =
      r * ∫ x in Metric.ball b (r * R), weakEnergyDensity hu x := by
  have hs := scaledDirichletEnergy_compAddSmul hu b
    (0 : EuclideanSpace ℝ (Fin 1)) hr hR
  have hexp : (2 : ℝ) - (1 : ℕ) = 1 := by norm_num
  simp only [scaledDirichletEnergy, hexp, Real.rpow_one, smul_zero, add_zero] at hs
  apply mul_left_cancel₀ hR.ne'
  calc
    _ = (r * R) * ∫ x in Metric.ball b (r * R), weakEnergyDensity hu x := hs
    _ = _ := by ring

/-- The actual energy of a one-dimensional blow-up is bounded by its radius
 times the original total Sobolev energy, whenever the ball is source-admissible. -/
theorem integral_weakEnergyDensity_blowup_le_mul_total_of_dimension_one
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (b : EuclideanSpace ℝ (Fin 1)) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hball : Metric.ball b (r * R) ⊆ Ω) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R,
      weakEnergyDensity (fun a => (hu a).compAddSmul b hr.ne') x) ≤
      r * ∫ x in Ω, weakEnergyDensity hu x := by
  rw [integral_weakEnergyDensity_blowup_eq_mul_of_dimension_one hu b hr hR]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set (integrable_weakEnergyDensity hu)
      (Eventually.of_forall (weakEnergyDensity_nonneg hu))
      (Eventually.of_forall hball)) hr.le

/-- Every positive sequence of one-dimensional blow-up radii tending to zero
 has vanishing actual energy on every fixed positive ball. -/
theorem tendsto_integral_weakEnergyDensity_blowup_zero_of_dimension_one
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (b : EuclideanSpace ℝ (Fin 1)) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball b ρ ⊆ Ω)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hlim : Tendsto r atTop (𝓝 0))
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun i => ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R,
      weakEnergyDensity (fun a => (hu a).compAddSmul b (hr i).ne') x)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun i => r i * R) atTop (𝓝 0) := by
    simpa only [zero_mul] using hlim.mul_const R
  have hsmall : ∀ᶠ i in atTop, r i * R ≤ ρ :=
    ((tendsto_order.mp ht).2 ρ hρ).mono fun _ hi => hi.le
  have hupper : ∀ᶠ i in atTop,
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R,
        weakEnergyDensity (fun a => (hu a).compAddSmul b (hr i).ne') x) ≤
        r i * ∫ x in Ω, weakEnergyDensity hu x := by
    filter_upwards [hsmall] with i hi
    exact integral_weakEnergyDensity_blowup_le_mul_total_of_dimension_one
      hu b (hr i) hR ((Metric.ball_subset_ball hi).trans hball)
  apply squeeze_zero'
    (Eventually.of_forall fun i => integral_nonneg fun x =>
      weakEnergyDensity_nonneg (fun a => (hu a).compAddSmul b (hr i).ne') x) hupper
  simpa only [zero_mul] using hlim.mul_const (∫ x in Ω, weakEnergyDensity hu x)

end DeGiorgi

end
