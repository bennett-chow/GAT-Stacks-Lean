/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-! Almost-everywhere relative metric density from the actual doubling measure. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace MeasureTheory

/-- At almost every point of a set for a locally doubling measure, the set is
arbitrarily relatively dense in every sufficiently small ball. The nearby
points are constructed from positive mass in moving Vitali balls. -/
theorem ae_eventually_closedBall_near_set
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsLocallyFiniteMeasure μ]
    [IsUnifLocDoublingMeasure μ] (G : Set X) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ z ∂μ.restrict G, ∀ᶠ R in 𝓝[>] (0 : ℝ),
      ∀ x ∈ closedBall z R, ∃ y ∈ G ∩ closedBall z ((1 + δ) * R), dist x y ≤ δ * R := by
  let v := IsUnifLocDoublingMeasure.vitaliFamily μ (1 / δ)
  filter_upwards [v.ae_tendsto_measure_inter_div G] with z hz
  have hpos := hz.eventually (lt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  obtain ⟨ε, hε, hsets⟩ := v.eventually_filterAt_iff.mp hpos
  have hbound : 0 < ε / (1 + δ) := div_pos hε (by linarith)
  filter_upwards [(gt_mem_nhds hbound).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with R hR hR0 x hx
  have hRpos : 0 < R := hR0
  have hmem : closedBall x (δ * R) ∈ v.setsAt z := by
    apply IsUnifLocDoublingMeasure.closedBall_mem_vitaliFamily_of_dist_le_mul μ
    · have heq : 1 / δ * (δ * R) = R := by field_simp
      rw [heq, dist_comm]
      exact hx
    · exact mul_pos hδ hRpos
  have hsub : closedBall x (δ * R) ⊆ closedBall z ε := by
    apply closedBall_subset_closedBall'
    have hd : dist x z ≤ R := hx
    have hh : R * (1 + δ) < ε := (lt_div_iff₀ (by linarith)).mp hR
    nlinarith
  have hpositive := hsets (closedBall x (δ * R)) hmem hsub
  have hmass : μ (G ∩ closedBall x (δ * R)) ≠ 0 := by
    intro heq
    rw [heq, ENNReal.zero_div] at hpositive
    exact lt_irrefl _ hpositive
  obtain ⟨y, hyG, hy⟩ := nonempty_of_measure_ne_zero hmass
  have hxy : dist x y ≤ δ * R := by simpa only [mem_closedBall, dist_comm] using hy
  refine ⟨y, ⟨hyG, ?_⟩, hxy⟩
  have hd : dist x z ≤ R := hx
  have htri := dist_triangle y x z
  rw [dist_comm y x] at htri
  change dist y z ≤ (1 + δ) * R
  nlinarith
end MeasureTheory
