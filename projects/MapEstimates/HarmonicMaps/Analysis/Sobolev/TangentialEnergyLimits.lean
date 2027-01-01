/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.BlowupBounds
import HarmonicMaps.Analysis.Sobolev.DirectionalEnergyLimits
import HarmonicMaps.Analysis.Sobolev.TangentialEnergy

/-!
# Vanishing plane energy in actual weak Sobolev limits

Bridge for Chapter5 `t:main_classical_strat`: weak convergence of
coordinate gradients and vanishing tangential energy imply zero weak derivative
in each direction of the specified plane. No representative is chosen here.
-/
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {us : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
  {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Vanishing energy along a fixed plane passes to actual weak Sobolev limits,
as the almost-everywhere vanishing of every fixed directional derivative. -/
theorem weakDifferential_ae_eq_zero_of_tendsto_tangential_energy
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω)
    (hweak : ∀ a (F : Lp E 2 (volume.restrict Ω) →L[ℝ] ℝ),
      Tendsto (fun i => F (gradLpOfWitness (hus i a))) atTop
        (𝓝 (F (gradLpOfWitness (hv a)))))
    (P : Submodule ℝ E)
    (hzero : Tendsto (fun i => ∫ x in Ω, weakTangentialEnergyDensity (hus i) P x)
      atTop (𝓝 0))
    {a : E} (ha : a ∈ P) :
    ∀ᵐ x ∂volume.restrict Ω, weakDifferential hv x a = 0 := by
  apply weakDifferential_ae_eq_zero_of_tendsto_energy hus hv hweak
    (W := fun _ => a) aestronglyMeasurable_const
    (Eventually.of_forall fun _ => le_refl ‖a‖)
  apply squeeze_zero (fun i => integral_nonneg fun _ => sq_nonneg _)
  · intro i
    calc
      _ ≤ ∫ x in Ω, weakTangentialEnergyDensity (hus i) P x * ‖a‖ ^ 2 :=
        integral_mono (memLp_weakDifferential_apply (hus i) a).norm.integrable_sq
          ((integrable_weakTangentialEnergyDensity (hus i) P).mul_const _) fun x =>
            norm_weakDifferential_apply_sq_le_tangentialEnergyDensity (hus i) P x ha
      _ = (∫ x in Ω, weakTangentialEnergyDensity (hus i) P x) * ‖a‖ ^ 2 :=
        integral_mul_const _ _
  · simpa only [zero_mul] using hzero.mul_const (‖a‖ ^ 2)

/-- Canonical blow-up tangential energy limits pass to any actual local
Sobolev witnesses for the same maps after a fixed finite tail. -/
theorem tendsto_tangential_blowup_energy_of_local_witnesses
    {u : E → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (b : E) {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.ball b ρ ⊆ Ω)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hlim : Tendsto r atTop (𝓝 0))
    (R : ℝ) (N : ℕ)
    (htail : ∀ i a, MemW1pWitness 2 (fun x => u (b + r (i + N) • x) a)
      (Metric.ball 0 R))
    (P : Submodule ℝ E)
    (hzero : Tendsto (fun i => ∫ x in Metric.ball 0 R,
      weakTangentialEnergyDensity
        (fun a => (hu a).compAddSmul b (hr i).ne') P x) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x in Metric.ball 0 R,
      weakTangentialEnergyDensity (htail i) P x) atTop (𝓝 0) := by
  have hsmall : ∀ᶠ i in atTop, r (i + N) * R ≤ ρ := by
    have hlimR : Tendsto (fun i => r (i + N) * R) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_mul] using
        (hlim.comp (tendsto_add_atTop_nat N)).mul_const R
    exact ((tendsto_order.mp hlimR).2 ρ hρ).mono fun _ hi => hi.le
  have heq : ∀ᶠ i in atTop,
      (∫ x in Metric.ball 0 R, weakTangentialEnergyDensity
        (fun a => (hu a).compAddSmul b (hr (i + N)).ne') P x) =
      ∫ x in Metric.ball 0 R, weakTangentialEnergyDensity (htail i) P x := by
    filter_upwards [hsmall] with i hi
    have hpre := ball_subset_blowup_domain b hball (hr (i + N)) hi
    let hc := fun a => ((hu a).compAddSmul b (hr (i + N)).ne').restrict
      isOpen_ball hpre
    have hD := weakDifferential_ae_eq isOpen_ball hc (htail i)
      (Eventually.of_forall fun _ => rfl)
    simp only [hc, weakDifferential_restrict] at hD
    apply integral_congr_ae
    filter_upwards [hD] with x hx
    simp only [weakTangentialEnergyDensity, hx]
  exact (hzero.comp (tendsto_add_atTop_nat N)).congr' heq

end DeGiorgi

end
