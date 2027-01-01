/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceLimitComparison
import RicciFlow.MeasureTheory.WassersteinOne.OptimalEmbeddedCoupling
import RicciFlow.MeasureTheory.Measure.SupportConvergence
import RicciFlow.MeasureTheory.Measure.SupportClosedEmbedding
import RicciFlow.MeasureTheory.WassersteinOne.PrimalTopology
/-! # Actual limit-coupling bounds from probability and row convergence -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u v w
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A J : Set ℝ}
/-- Derive the bound for EVERY fixed terminal coupling directly from actual
W1 distinguished-probability convergence, full target support and convergence
of all actual pointwise backward-row approximations. Optimal original-source
couplings and terminal point approximations are CONSTRUCTED in the proof. -/
theorem lintegral_kernelTransportCost_le_of_probability_and_row_limits
    (C : Correspondence.{u, v} F A) (φ : ℕ → ι) (i j : ι)
    (μ : ∀ n, (F n).ConjugateHeatFlow) (s t : A)
    [CompleteSpace (C.Space s)] [SeparableSpace (C.Space s)]
    [CompleteSpace (C.Space t)] [SeparableSpace (C.Space t)]
    (hs : ∀ n, (s : ℝ) ∈ C.times (φ n)) (ht : ∀ n, (t : ℝ) ∈ C.times (φ n))
    (hsi : (s : ℝ) ∈ C.times i) (hti : (t : ℝ) ∈ C.times i)
    (hsj : (s : ℝ) ∈ C.times j) (htj : (t : ℝ) ∈ C.times j)
    (hst : s ≤ t) (hsJ : (s : ℝ) ∈ J) (htJ : (t : ℝ) ∈ J)
    {q : Measure ((F i).Slice ⟨t, C.subset_domain i hti⟩ ×
      (F j).Slice ⟨t, C.subset_domain j htj⟩)}
    (hq : q.IsCoupling ((μ i).probability ⟨t, C.subset_domain i hti⟩)
      ((μ j).probability ⟨t, C.subset_domain j htj⟩))
    (hfull : ((μ j).probability ⟨t, C.subset_domain j htj⟩ :
      Measure ((F j).Slice ⟨t, C.subset_domain j htj⟩)).support = univ)
    (hp : Tendsto (fun n => wassersteinOnePrimal
      (((μ (φ n)).probability ⟨t, C.subset_domain (φ n) (ht n)⟩).map
        (C.embedding (φ n) ⟨t, ht n⟩))
      (((μ j).probability ⟨t, C.subset_domain j htj⟩).map (C.embedding j ⟨t, htj⟩)))
        atTop (𝓝 0))
    (hk : ∀ (y : (F j).Slice ⟨t, C.subset_domain j htj⟩)
      (xn : ∀ n, (F (φ n)).Slice ⟨t, C.subset_domain (φ n) (ht n)⟩),
      Tendsto (fun n => C.embedding (φ n) ⟨t, ht n⟩ (xn n)) atTop
        (𝓝 (C.embedding j ⟨t, htj⟩ y)) →
      Tendsto (fun n => C.kernelTransportCost (φ n) j
        ⟨s, hs n, hsj⟩ ⟨t, ht n, htj⟩ hst (xn n, y)) atTop (𝓝 0))
    (D : ℝ≥0∞)
    (hD : ∀ᶠ n in atTop, C.fDistanceWithin i (φ n) (μ i) (μ (φ n)) J ≤ D) :
    (∫⁻ z, C.kernelTransportCost i j ⟨s, hsi, hsj⟩ ⟨t, hti, htj⟩ hst z ∂q) ≤
      (∫⁻ z, edist (C.embedding i ⟨t, hti⟩ z.1) (C.embedding j ⟨t, htj⟩ z.2) ∂q) + 2 * D := by
  classical
  choose p hpc hcost using fun n =>
    exists_isCoupling_lintegral_embedded_edist_eq
      ((μ (φ n)).probability ⟨t, C.subset_domain (φ n) (ht n)⟩)
      ((μ j).probability ⟨t, C.subset_domain j htj⟩)
      (C.embedding (φ n) ⟨t, ht n⟩) (C.embedding j ⟨t, htj⟩)
      (C.isometry_embedding (φ n) ⟨t, ht n⟩).isClosedEmbedding.measurableEmbedding
      (C.isometry_embedding j ⟨t, htj⟩).isClosedEmbedding.measurableEmbedding
  apply C.lintegral_kernelTransportCost_le_of_approaching_flows
    φ i j μ s t hs ht hsi hti hsj htj hst hsJ htJ hq p hpc
    (hp.congr (fun n => (hcost n).symm)) ?_ D hD
  intro y
  have hsupport : C.embedding j ⟨t, htj⟩ y ∈
      (((μ j).probability ⟨t, C.subset_domain j htj⟩).map
        (C.embedding j ⟨t, htj⟩) : Measure (C.Space t)).support := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.support_map_of_isClosedEmbedding _
      (C.isometry_embedding j ⟨t, htj⟩).isClosedEmbedding, hfull]
    exact ⟨y, mem_univ _, rfl⟩
  obtain ⟨xn, hxn⟩ := exists_tendsto_points_of_mem_support_map_limit
    (fun n => (μ (φ n)).probability ⟨t, C.subset_domain (φ n) (ht n)⟩)
    (fun n => C.embedding (φ n) ⟨t, ht n⟩)
    (fun n => C.measurable_embedding (φ n) ⟨t, ht n⟩)
    (tendsto_of_wassersteinOnePrimal_tendsto_zero hp) hsupport
  exact ⟨xn, hxn, hk y xn hxn⟩
end Bamler.MetricFlow.Correspondence
