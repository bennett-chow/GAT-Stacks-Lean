/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.EnergyMeasure
import HarmonicMaps.MeasureTheory.FiniteMeasureCompactness

/-!
# Subsequence compactness of actual energy measures

A uniform energy bound on a bounded Euclidean domain produces a weakly convergent
subsequence of the actual finite energy measures, allowing varying finite target
dimensions. Concentration, including on the
boundary of the domain, is retained. No stationarity or map convergence is needed.

Source: Chow--Jiang--Naber, `Chapter4.tex`, `t:stationary_tangents` (1), snapshot
`received-2026-10-23`. This is the fixed-domain measure step, not full tangent-pair existence.
-/
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Uniform energy on a bounded domain gives an actual weakly convergent subsequence
of energy measures. The limit has the same mass bound and is supported on the closure. -/
theorem exists_subsequence_tendsto_weakEnergyMeasure_varying_target
    {targetDim : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (targetDim i))}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hΩb : Bornology.IsBounded Ω) {Λ : ℝ}
    (hΛ : ∀ i, (∫ y in Ω, weakEnergyDensity (hus i) y) ≤ Λ) :
    ∃ μ : FiniteMeasure E, (μ : Measure E).real univ ≤ Λ ∧ μ (closure Ω)ᶜ = 0 ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧
        Tendsto (fun i => weakEnergyMeasure (hus (s i))) atTop (𝓝 μ) := by
  have hΛ0 : 0 ≤ Λ := (integral_nonneg (weakEnergyDensity_nonneg (hus 0))).trans (hΛ 0)
  have hmass (i : ℕ) : (weakEnergyMeasure (hus i)).mass ≤ Λ.toNNReal := by
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal Λ hΛ0]
    change (weakEnergyMeasure (hus i) : Measure E).real univ ≤ Λ
    rw [weakEnergyMeasure_real_univ]
    exact hΛ i
  obtain ⟨μ, hμ, hsupp, s, hs, hlim⟩ := FiniteMeasure.exists_subsequence_tendsto_of_isCompact
    (fun i => weakEnergyMeasure (hus i)) Λ.toNNReal hmass hΩb.isCompact_closure
    (fun i => weakEnergyMeasure_compl_eq_zero (hus i) isClosed_closure.measurableSet subset_closure)
  refine ⟨μ, ?_, hsupp, s, hs, hlim⟩
  have hh := NNReal.coe_le_coe.mpr hμ
  rwa [Real.coe_toNNReal Λ hΛ0] at hh

/-- Fixed-target specialization of actual finite energy-measure compactness. -/
theorem exists_subsequence_tendsto_weakEnergyMeasure
    {us : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hΩb : Bornology.IsBounded Ω) {Λ : ℝ}
    (hΛ : ∀ i, (∫ y in Ω, weakEnergyDensity (hus i) y) ≤ Λ) :
    ∃ μ : FiniteMeasure E, (μ : Measure E).real univ ≤ Λ ∧ μ (closure Ω)ᶜ = 0 ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧
        Tendsto (fun i => weakEnergyMeasure (hus (s i))) atTop (𝓝 μ) :=
  exists_subsequence_tendsto_weakEnergyMeasure_varying_target hus hΩb hΛ
end DeGiorgi
