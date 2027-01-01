/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairCompactnessClass
import RicciFlow.Bamler.Compactness.Stability
/-! # Exact controlled bounds for fully retained isometric representatives -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlowPair
/-- Exact Definition7.1 bounds transfer to any representative isometric at EVERY
ambient time. This includes the actual left-limit variance, not merely past bounds. -/
theorem CompactnessBounds.of_full_aeIsometry
    {I : Set ℝ} {P Q : MetricFlowPair.{u} I} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hP : P.CompactnessBounds I H V b r) (e : P.AEIsometry Q)
    (he : e.IsFullyDefinedOn I) : Q.CompactnessBounds I H V b r := by
  have hIP : P.times = I := subset_antisymm P.subset hP.fully
  have hIQ : Q.times = I := subset_antisymm Q.subset (he.trans e.subset_right)
  rcases P with ⟨IP, hsubP, hnullP, FP, μP, hsupportP⟩
  rcases Q with ⟨IQ, hsubQ, hnullQ, FQ, μQ, hsupportQ⟩
  change IP = I at hIP
  change IQ = I at hIQ
  subst IP
  subst IQ
  let φ : MetricFlow.FlowIsometry FP FQ := {
    slice := fun t => e.iso.slice ⟨t, he t.2⟩
    map_kernel := fun s t hst x => e.iso.map_kernel ⟨s, he s.2⟩ ⟨t, he t.2⟩ hst x }
  have hμ (t : I) : (μP.probability t).map (φ.slice t) = μQ.probability t := by
    apply Subtype.ext
    exact e.map_probability ⟨t, he t.2⟩
  have hv : μP.variance = μQ.variance := by
    funext t
    have hv := metricVariance_map_isometry (μP.probability t : Measure (FP.Slice t))
      (μP.probability t) (φ.slice t).isometry
    have hm := congrArg (fun q : ProbabilityMeasure (FQ.Slice t) =>
      (q : Measure (FQ.Slice t))) (hμ t)
    rw [ProbabilityMeasure.toMeasure_map] at hm
    rw [hm] at hv
    exact hv.symm
  refine ⟨subset_rfl, (φ.isHConcentrated_iff H).mp hP.concentrated, ?_, ?_⟩
  · intro hT
    have hm := (Compactness.hasVarianceMassBounds_map_isometry
      (μP.probability ⟨sSup I, hT⟩) (φ.slice ⟨sSup I, hT⟩).isometry r V b).mpr
      (hP.terminal hT)
    rw [hμ] at hm
    exact hm
  · intro hT
    change μQ.leftVarianceLimsup (sSup I) ≤ _
    change (comap (Subtype.val : I → ℝ) (𝓝[<] sSup I)).limsup μQ.variance ≤ _
    rw [← hv]
    exact hP.left_limit hT
/-- Membership of the fully-retained quotient class is equivalent to the exact
representative bounds; no better representative is silently substituted. -/
theorem compactnessBounds_iff_mem_full_class
    {I : Set ℝ} (P : MetricFlowPair.{u} I) (hfull : P.IsFullyDefinedOn I)
    (H V : NNReal) (b : ℝ → ℝ) (r : ℝ) :
    P.CompactnessBounds I H V b r ↔ MetricFlowPairSpace.ofPair P hfull ∈
      MetricFlowPairSpace.compactnessClass I I H V b r := by
  constructor
  · intro hP
    exact ⟨P, hP, rfl⟩
  · rintro ⟨Q, hQ, heq⟩
    obtain ⟨e, he⟩ := (MetricFlowPairSpace.ofPair_eq_iff Q P hQ.fully hfull).mp heq
    exact hQ.of_full_aeIsometry e he
end Bamler.MetricFlowPair
