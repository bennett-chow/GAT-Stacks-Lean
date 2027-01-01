/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.BlowupWeakLimits
import HarmonicMaps.Analysis.Sobolev.EnergyMeasureDilation
import HarmonicMaps.Analysis.Sobolev.StationarityScaling
import HarmonicMaps.MeasureTheory.HomogeneousMeasure

/-!
# Homogeneity of actual tangent energy measures

A global vague energy limit of stationary blow-ups is homogeneous of degree d−2.
Every smooth test is handled on one eventual common ball, and the measure-theoretic
Euler identity extends the conclusion to all compact continuous profiles.
-/
open MeasureTheory Filter Set
open scoped ENNReal Topology CompactlySupported
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Every global vague energy limit of actual stationary blow-ups is homogeneous.
The convergence hypotheses concern only compact continuous tests on eventual domains. -/
theorem IsDomainStationary.integral_comp_smul_tangent_energy
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 2 ≤ d) (hΩ : MeasurableSet Ω)
    (b : E) {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.ball b ρ ⊆ Ω)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hlim : Tendsto r atTop (𝓝 0))
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    (hlocal : ∀ j : ℕ, ∃ (N : ℕ)
      (hus : ∀ i a, MemW1pWitness 2 (fun x => u (b + r (i + N) • x) a)
        (Metric.ball 0 ((j : ℝ) + 1))),
      ∀ φ : C_c(E, ℝ), tsupport φ ⊆ Metric.ball 0 ((j : ℝ) + 1) →
        Tendsto (fun i => ∫ x in Metric.ball 0 ((j : ℝ) + 1), weakEnergyDensity (hus i) x * φ x)
          atTop (𝓝 (∫ x, φ x ∂μ)))
    {φ : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    {t : ℝ} (ht : 0 < t) :
    (∫ x, φ (t • x) ∂μ) = t ^ (2 - (d : ℝ)) * ∫ x, φ x ∂μ := by
  have hgen (ψ : E → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
      (∫ x, ((d : ℝ) - 2) * ψ x + fderiv ℝ ψ x x ∂μ) = 0 := by
    obtain ⟨C, hC⟩ := hψc.isBounded.exists_norm_le
    obtain ⟨j, hj⟩ := exists_nat_gt C
    let R : ℝ := (j : ℝ) + 1
    have hR : 0 < R := by dsimp only [R]; positivity
    have hψs : tsupport ψ ⊆ Metric.ball (0 : E) R := by
      intro x hx
      simpa only [Metric.mem_ball, dist_zero_right, R] using
        (hC x hx).trans_lt (hj.trans (lt_add_one _))
    obtain ⟨N, hus, htests⟩ := hlocal j
    have htR : Tendsto (fun i => r (i + N) * R) atTop (𝓝 0) := by
      simpa only [zero_mul, Function.comp_def] using
        (hlim.comp (tendsto_add_atTop_nat N)).mul_const R
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp htR).2 ρ hρ)
    have hsmall (i : ℕ) : r (i + M + N) * R ≤ ρ :=
      (hM (i + M) (Nat.le_add_left _ _)).le
    have hpre (i : ℕ) : Metric.ball (0 : E) R ⊆ (fun x => b + r (i + M + N) • x) ⁻¹' Ω :=
      ball_subset_blowup_domain b hball (hr _) (hsmall i)
    let hc (i : ℕ) (a : Fin n) :=
      ((hu a).compAddSmul b (hr (i + M + N)).ne').restrict Metric.isOpen_ball (hpre i)
    have hstationary (i : ℕ) : IsDomainStationary (hus (i + M)) := by
      have hh : IsDomainStationary (hc i) :=
        (h.compAddSmul b (hr (i + M + N)).ne').restrict
          (hΩ.preimage (by fun_prop)) Metric.isOpen_ball (hpre i)
      exact hh.congr_ae Metric.isOpen_ball (Eventually.of_forall fun _ => rfl)
    have hbound (i : ℕ) : (∫ x in Metric.ball 0 R, weakEnergyDensity (hus (i + M)) x) ≤
        R ^ ((d : ℝ) - 2) * scaledDirichletEnergy hu b ρ := by
      have he := weakEnergyDensity_ae_eq Metric.isOpen_ball (hus (i + M)) (hc i)
        (Eventually.of_forall fun _ => rfl)
      rw [integral_congr_ae he]
      exact h.integral_weakEnergyDensity_blowup_le hΩ b hρ hball (hr _) hR (hsmall i)
    have hrlim : Tendsto (fun i => r (i + M + N)) atTop (𝓝 0) :=
      (hlim.comp (tendsto_add_atTop_nat N)).comp (tendsto_add_atTop_nat M)
    apply integral_dilation_generator_energy_limit_eq_zero measurableSet_ball
      Metric.isBounded_ball (fun i => hus (i + M)) hstationary hbound
      (fun f hf => (htests f hf).comp (tendsto_add_atTop_nat M))
      (h.tendsto_radial_weakEnergy_blowup_witnesses_zero hd hΩ b hρ hball
        (fun i => hr (i + M + N)) hrlim hR (fun i => hus (i + M))) hψ hψc hψs
  simpa only [neg_sub] using integral_comp_smul_eq_of_dilation_generator_eq_zero
    hgen hφ hφc ht
end DeGiorgi
