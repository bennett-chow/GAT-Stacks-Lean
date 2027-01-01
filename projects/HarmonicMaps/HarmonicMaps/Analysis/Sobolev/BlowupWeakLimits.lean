/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.BlowupRadialEnergy
import HarmonicMaps.Analysis.Sobolev.BlowupBounds
import HarmonicMaps.Analysis.Sobolev.DirectionalEnergyLimits

/-!
# Radial derivatives of actual stationary blow-up limits

The vanishing radial energy of the original stationary map passes to every actual
local weak H¹ blow-up limit. Weak-gradient uniqueness identifies the witnesses
returned by compactness with the affine-chain-rule witnesses on the eventual
common domain. No stationarity of the weak limit is used.

Source: Chow--Jiang--Naber, `Chapter4.tex`, `t:stationary_tangents`(2), snapshot
`received-2026-10-23`. Choosing a pointwise invariant representative is a separate
step from this a.e. derivative identity.
-/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)
variable {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Radial energies of arbitrary actual local Sobolev blow-up witnesses tend to zero. -/
theorem IsDomainStationary.tendsto_radial_weakEnergy_blowup_witnesses_zero
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 2 ≤ d) (hΩ : MeasurableSet Ω)
    (b : E) {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.ball b ρ ⊆ Ω)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hlim : Tendsto r atTop (𝓝 0))
    {R : ℝ} (hR : 0 < R)
    (hus : ∀ i a, MemW1pWitness 2 (fun x => u (b + r i • x) a) (Metric.ball 0 R))
 :
    Tendsto (fun i => ∫ x in Metric.ball (0 : E) R,
      ‖weakDifferential (hus i) x x‖ ^ 2) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => r i * R) atTop (𝓝 0) := by
    simpa only [zero_mul] using hlim.mul_const R
  have hsmall : ∀ᶠ i in atTop, r i * R ≤ ρ :=
    ((tendsto_order.mp ht).2 ρ hρ).mono fun _ hi => hi.le
  have heq : (fun i => ∫ x in Metric.ball (0 : E) R,
      ‖weakDifferential (hus i) x x‖ ^ 2) =ᶠ[atTop]
      (fun i => ∫ x in Metric.ball (0 : E) R,
        ‖weakDifferential (fun a => (hu a).compAddSmul b (hr i).ne') x x‖ ^ 2) := by
    filter_upwards [hsmall] with i hi
    have hpre := ball_subset_blowup_domain b hball (hr i) hi
    have hae := weakDifferential_ae_eq Metric.isOpen_ball (hus i)
      (fun a => ((hu a).compAddSmul b (hr i).ne').restrict Metric.isOpen_ball hpre)
      (Eventually.of_forall fun _ => rfl)
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    rw [hx]
    rfl
  exact (h.tendsto_radial_weakEnergy_blowup_zero hd hΩ b hρ hball hr hlim hR).congr'
    heq.symm

/-- Every local weak H¹ limit of actual stationary blow-ups has zero radial weak derivative. -/
theorem IsDomainStationary.weakDifferential_radial_ae_eq_zero_of_blowup_limit
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 2 ≤ d) (hΩ : MeasurableSet Ω)
    (b : E) {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.ball b ρ ⊆ Ω)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hlim : Tendsto r atTop (𝓝 0))
    {R : ℝ} (hR : 0 < R)
    (hus : ∀ i a, MemW1pWitness 2 (fun x => u (b + r i • x) a) (Metric.ball 0 R))
    (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) (Metric.ball 0 R))
    (hweak : ∀ a (F : Lp E 2 (volume.restrict (Metric.ball 0 R)) →L[ℝ] ℝ),
      Tendsto (fun i => F (gradLpOfWitness (hus i a))) atTop
        (𝓝 (F (gradLpOfWitness (hv a))))) :
    ∀ᵐ x ∂volume.restrict (Metric.ball 0 R), weakDifferential hv x x = 0 := by
  have hz := h.tendsto_radial_weakEnergy_blowup_witnesses_zero hd hΩ b hρ hball hr hlim hR hus
  simpa only [sub_zero] using weakDifferential_radial_ae_eq_zero_of_tendsto_energy
    Metric.isBounded_ball hus hv hweak 0 (by simpa only [sub_zero] using hz)
end DeGiorgi
