/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.VariableAnchorCoarseSlope

/-! Simultaneous coarse slopes and local mean energy-density oscillation. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
namespace MeasureTheory

/-- Variable local anchor estimates and actual Lebesgue differentiation
simultaneously give coarse pair bounds and arbitrarily small mean oscillation
of the squared slope on the triple ball, at almost every good center. -/
theorem ae_eventually_coarse_slope_and_energy_oscillation
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsLocallyFiniteMeasure μ]
    [IsUnifLocDoublingMeasure μ] {F : X → ℝ} {A ξ χ : ℝ≥0}
    (hF : LipschitzWith A F) (hξ : 0 < ξ) (hχ : 0 < χ)
    {G : Set X} (hG : MeasurableSet G) (K : X → ℝ)
    (hK : ∀ x ∈ G, 0 ≤ K x) (hKI : LocallyIntegrable (fun x => K x ^ 2) μ)
    (hlocal : ∀ x ∈ G, ∃ r : ℝ, 0 < r ∧
      ∀ y, dist x y < r → |F x - F y| ≤ K x * dist x y)
    {ψ : ℝ} (hψ : 0 < ψ) :
    ∀ᵐ z ∂μ.restrict G, ∀ᶠ R in 𝓝[>] (0 : ℝ),
      (∀ x ∈ closedBall z R, ∀ y ∈ closedBall z R, (ξ : ℝ) * R < dist x y →
        |F x - F y| ≤ (K z + χ) * dist x y) ∧
      (⨍ y in closedBall z (3 * R), |K y ^ 2 - K z ^ 2| ∂μ) < ψ := by
  let v := IsUnifLocDoublingMeasure.vitaliFamily μ 0
  filter_upwards [ae_eventually_coarse_slope_of_variable_local_anchors
    μ hF hξ hχ hG K hK hlocal,
    ae_restrict_of_ae (v.ae_tendsto_average_norm_sub hKI)] with z hcoarse havg
  obtain ⟨ε, hε, hsets⟩ := v.eventually_filterAt_iff.mp
    (havg.eventually (gt_mem_nhds hψ))
  filter_upwards [hcoarse,
    (gt_mem_nhds (div_pos hε (by norm_num : (0 : ℝ) < 3))).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with R hR hsmall hRpos
  refine ⟨hR, ?_⟩
  have hpos : 0 < R := hRpos
  have hmem : closedBall z (3 * R) ∈ v.setsAt z :=
    IsUnifLocDoublingMeasure.closedBall_mem_vitaliFamily_of_dist_le_mul μ
      (by simp) (by positivity)
  have hsub : closedBall z (3 * R) ⊆ closedBall z ε :=
    closedBall_subset_closedBall (by linarith)
  simpa only [Real.norm_eq_abs] using hsets (closedBall z (3 * R)) hmem hsub
end MeasureTheory
