/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TimeContinuity
/-! # Locality of the universal time-continuity definition
Restricting to any neighborhood of the reference time preserves and reflects
the definition, while its quantification over all time subsets is retained.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- The universal time-continuity property is local in the time domain. -/
theorem IsTimeContinuousAt.of_restrict_of_mem_nhds
    (F : MetricFlow.{u} I) {J : Set ℝ} (hJI : J ⊆ I) (t₀ : I)
    (h₀ : (t₀ : ℝ) ∈ J)
    (hnear : {t : I | (t : ℝ) ∈ J} ∈ 𝓝 t₀)
    (hc : (F.restrict hJI).IsTimeContinuousAt ⟨t₀, h₀⟩) :
    F.IsTimeContinuousAt t₀ := by
  intro K hKI h₀K μ hfin
  let L := K ∩ J
  have hLJ : L ⊆ J := inter_subset_right
  let μL : ((F.restrict hJI).restrict hLJ).ConjugateHeatFlow :=
    ⟨fun t => μ.probability ⟨t, t.property.1⟩,
      fun s t hst => μ.reproduction ⟨s, s.property.1⟩ ⟨t, t.property.1⟩ hst⟩
  have hcL := hc L hLJ ⟨h₀K, h₀⟩ μL (fun t => hfin ⟨t, t.property.1⟩)
  have hnearK : {t : K | (t : ℝ) ∈ J} ∈ 𝓝 (⟨t₀, h₀K⟩ : K) :=
    ((continuous_inclusion hKI).tendsto ⟨t₀, h₀K⟩).eventually hnear
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnearK
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hgood⟩ := Metric.continuousAt_iff.mp hcL ε hε
  refine ⟨min δ r, lt_min hδ hr, ?_⟩
  intro t ht
  have htJ : (t : ℝ) ∈ J := hball (ht.trans_le (min_le_right δ r))
  exact hgood (show dist (⟨t, t.property, htJ⟩ : L) ⟨t₀, h₀K, h₀⟩ < δ from
    ht.trans_le (min_le_left δ r))
end Bamler.MetricFlow
