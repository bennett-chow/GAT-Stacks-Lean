/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.EventualCompactness
import HarmonicMaps.Analysis.Sobolev.BlowupBounds

/-!
# Compactness of actual stationary Euclidean blow-ups

A positive sequence of scales tending to zero at an interior point has one
subsequence with an actual local Sobolev map limit and a global nonnegative
Radon energy defect. The target is any bounded closed subset of Euclidean space.

Source: Chow--Jiang--Naber, `Chapter4.tex`, `t:stationary_tangents`(1), snapshot
`received-2026-10-23`. This is the Euclidean-source compactness conclusion;
radial representatives and homogeneity of the defect are separate conclusions.
-/
open MeasureTheory Filter Set
open scoped ENNReal Topology CompactlySupported
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Actual stationary blow-ups admit a local weak H¹ limit and a nonnegative
Radon defect along one subsequence. No stationarity of the limit is asserted. -/
theorem IsDomainStationary.exists_tangent_energy_pair [NeZero d]
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (b : E) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball b ρ ⊆ Ω)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hlim : Tendsto r atTop (𝓝 0))
    {K : Set T} (hK : IsClosed K) (hKb : Bornology.IsBounded K)
    (himage : ∀ᵐ x ∂volume.restrict Ω, u x ∈ K) :
    ∃ (s : ℕ → ℕ) (v : E → T) (μ ν : Measure E),
      StrictMono s ∧ (∀ᵐ x ∂volume, v x ∈ K) ∧
      μ.Regular ∧ IsFiniteMeasureOnCompacts μ ∧ ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      ∀ j : ℕ, ∃ (N : ℕ)
        (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) (Metric.ball 0 ((j : ℝ) + 1)))
        (htail : ∀ i a, MemW1pWitness 2 (fun x => u (b + r (s (i + N)) • x) a)
          (Metric.ball 0 ((j : ℝ) + 1))),
        MemLp v 2 (volume.restrict (Metric.ball 0 ((j : ℝ) + 1))) ∧
        Tendsto (fun i => eLpNorm (fun x => u (b + r (s i) • x) - v x) 2
          (volume.restrict (Metric.ball 0 ((j : ℝ) + 1)))) atTop (𝓝 0) ∧
        (∀ a (F : Lp E 2 (volume.restrict (Metric.ball 0 ((j : ℝ) + 1))) →L[ℝ] ℝ),
          Tendsto (fun i => F (gradLpOfWitness (htail i a))) atTop
            (𝓝 (F (gradLpOfWitness (hv a))))) ∧
        ∀ φ : C_c(E, ℝ), tsupport φ ⊆ Metric.ball 0 ((j : ℝ) + 1) →
          Tendsto (fun i => ∫ x in Metric.ball 0 ((j : ℝ) + 1),
            weakEnergyDensity (htail i) x * φ x) atTop (𝓝 (∫ x, φ x ∂μ)) ∧
          (∫ x, φ x ∂μ) = (∫ x in Metric.ball 0 ((j : ℝ) + 1),
            weakEnergyDensity hv x * φ x) + ∫ x, φ x ∂ν := by
  let R (j : ℕ) : ℝ := (j : ℝ) + 1
  have hR (j : ℕ) : 0 < R j := by dsimp only [R]; positivity
  have hmono : Monotone (fun j => Metric.ball (0 : E) (R j)) := by
    intro i j hij
    apply Metric.ball_subset_ball
    dsimp only [R]
    gcongr
  have hcover : ∀ C : Set E, IsCompact C → ∃ j, C ⊆ Metric.ball 0 (R j) := by
    intro C hC
    obtain ⟨D, hD⟩ := hC.isBounded.exists_norm_le
    obtain ⟨j, hj⟩ := exists_nat_gt D
    refine ⟨j, ?_⟩
    intro x hx
    have hn : ‖x‖ < R j := (hD x hx).trans_lt (hj.trans (lt_add_one _))
    simpa only [Metric.mem_ball, dist_zero_right] using hn
  have hsmall (j : ℕ) : ∃ N : ℕ, ∀ i ≥ N, r i * R j ≤ ρ := by
    have hj : Tendsto (fun i => r i * R j) atTop (𝓝 0) := by
      simpa only [zero_mul] using hlim.mul_const (R j)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hj).2 ρ hρ)
    exact ⟨N, fun i hi => (hN i hi).le⟩
  choose N hN using hsmall
  have hpre (j i : ℕ) (hi : N j ≤ i) :
      Metric.ball (0 : E) (R j) ⊆ (fun x => b + r i • x) ⁻¹' Ω :=
    ball_subset_blowup_domain b hball (hr i) (hN j i hi)
  let hus (j i : ℕ) (hi : N j ≤ i) (a : Fin n) :
      MemW1pWitness 2 (fun x => u (b + r i • x) a) (Metric.ball 0 (R j)) :=
    ((hu a).compAddSmul b (hr i).ne').restrict Metric.isOpen_ball (hpre j i hi)
  have him (j i : ℕ) (hi : N j ≤ i) :
      ∀ᵐ x ∂volume.restrict (Metric.ball (0 : E) (R j)), u (b + r i • x) ∈ K :=
    ((quasiMeasurePreserving_add_smul_restrict volume b (hr i).ne' Ω).ae himage).filter_mono
      (ae_mono (Measure.restrict_mono_set volume (hpre j i hi)))
  obtain ⟨M, hM⟩ := hKb.exists_norm_le
  have hA (j i : ℕ) (hi : N j ≤ i) :
      (∫ x in Metric.ball (0 : E) (R j), ‖u (b + r i • x)‖ ^ 2) ≤
        M ^ 2 * volume.real (Metric.ball (0 : E) (R j)) := by
    have hm := MemLp.of_eval_piLp (fun a => (hus j i hi a).memLp)
    calc
      _ ≤ ∫ _ in Metric.ball (0 : E) (R j), M ^ 2 := by
        apply integral_mono_ae hm.norm.integrable_sq integrableOn_const
        filter_upwards [him j i hi] with x hx
        exact pow_le_pow_left₀ (norm_nonneg _) (hM _ hx) 2
      _ = _ := by simp [mul_comm]
  have hΛ (j i : ℕ) (hi : N j ≤ i) :
      (∫ x in Metric.ball (0 : E) (R j), weakEnergyDensity (hus j i hi) x) ≤
        R j ^ ((d : ℝ) - 2) * scaledDirichletEnergy hu b ρ :=
    h.integral_weakEnergyDensity_blowup_le hΩ b hρ hball (hr i) (hR j) (hN j i hi)
  obtain ⟨s, v, μ, ν, hs, hvK, hmreg, hmfin, hnreg, hnfin, hall⟩ :=
    exists_subsequence_locally_weakH1_energy_defect_of_eventual_domains
      (fun _ => (0 : E)) R hR hmono hcover N hus
      (fun j => M ^ 2 * volume.real (Metric.ball (0 : E) (R j)))
      (fun j => R j ^ ((d : ℝ) - 2) * scaledDirichletEnergy hu b ρ)
      hA hΛ hK him
  refine ⟨s, v, μ, ν, hs, hvK, hmreg, hmfin, hnreg, hnfin, ?_⟩
  intro j
  exact ⟨N j, hall j⟩
end DeGiorgi
