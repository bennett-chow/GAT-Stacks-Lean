/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ComparisonRetainGoodTimes
import RicciFlow.Bamler.MetricFlow.CorrespondenceDistance
import RicciFlow.MeasureTheory.Measure.SummableTails
/-! # Decreasing exceptional sets and uniform good-tail convergence -/
universe u v w
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A J : Set ℝ}
/-- Actual comparisons with summable squared radii give decreasing exceptional
sets of vanishing volume, retaining J, and uniform convergence on each whole good tail. -/
theorem exists_decreasing_exceptional_of_comparisons
    (C : Correspondence.{u, v} F A) (μ : ∀ i, (F i).ConjugateHeatFlow)
    (φ : ℕ → ι) (j : ι) {r : ℕ → ℝ}
    (B : ∀ n, C.AdmissibleComparison (φ n) j (μ (φ n)) (μ j) J (r n))
    (hr : (∑' n, ENNReal.ofReal (r n ^ 2)) ≠ ∞)
    (hr0 : Tendsto (fun n => ENNReal.ofReal (r n)) atTop (𝓝 0)) :
    ∃ E : ℕ → Set ℝ, Antitone E ∧
      (∀ N, NullMeasurableSet (E N) volume ∧ E N ⊆ A ∧ J ⊆ A \ E N) ∧
      Tendsto (fun N => volume (E N)) atTop (𝓝 0) ∧ volume (⋂ N, E N) = 0 ∧
      (∀ N, Tendsto (fun n => C.fDistanceWithin (φ n) j (μ (φ n)) (μ j) (A \ E N))
        atTop (𝓝 0)) ∧
      ∀ t ∈ A \ ⋂ N, E N, Tendsto
        (fun n => C.fDistanceWithin (φ n) j (μ (φ n)) (μ j) (J ∪ {t})) atTop (𝓝 0) := by
  let E N := ⋃ n ≥ N, (B n).exceptional
  have hanti : Antitone E := by
    intro M N hMN t ht
    obtain ⟨n, hn⟩ := mem_iUnion.mp ht
    obtain ⟨hn, htn⟩ := mem_iUnion.mp hn
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hMN.trans hn, htn⟩⟩
  have hsum : (∑' n, volume (B n).exceptional) ≠ ∞ :=
    ne_top_of_le_ne_top hr (ENNReal.tsum_le_tsum fun n => (B n).volume_le)
  have hlim : Tendsto (fun N => volume (E N)) atTop (𝓝 0) :=
    tendsto_measure_biUnion_ge_zero_of_summable volume _ hsum
  have hret N : J ⊆ A \ E N := by
    intro t ht
    refine ⟨((B 0).retained ht).1, ?_⟩
    intro hbad
    obtain ⟨n, hn⟩ := mem_iUnion.mp hbad
    obtain ⟨_, htn⟩ := mem_iUnion.mp hn
    exact ((B n).retained ht).2 htn
  have hconv N : Tendsto
      (fun n => C.fDistanceWithin (φ n) j (μ (φ n)) (μ j) (A \ E N)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr0
      (Eventually.of_forall fun _ => bot_le)
    filter_upwards [eventually_ge_atTop N] with n hn
    apply fDistanceWithin_le_of_comparison ((B n).retainGoodTimes ?_)
    intro t ht
    exact ⟨ht.1, fun hbad => ht.2 (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hn, hbad⟩⟩)⟩
  refine ⟨E, hanti, ?_, hlim, ?_, hconv, ?_⟩
  · intro N
    refine ⟨NullMeasurableSet.iUnion fun n => NullMeasurableSet.iUnion fun _ =>
      (B n).measurable_exceptional, ?_, hret N⟩
    intro t ht
    obtain ⟨n, hn⟩ := mem_iUnion.mp ht
    obtain ⟨_, htn⟩ := mem_iUnion.mp hn
    exact (B n).exceptional_subset htn
  · apply le_antisymm _ bot_le
    exact ge_of_tendsto hlim (Eventually.of_forall fun N => measure_mono (iInter_subset E N))
  · intro t ht
    have hex : ∃ N, t ∉ E N := by simpa only [mem_iInter, not_forall] using ht.2
    obtain ⟨N, hN⟩ := hex
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv N)
      (fun _ => bot_le)
    intro n
    apply fDistanceWithin_mono_retained
    exact union_subset (hret N) (singleton_subset_iff.mpr ⟨ht.1, hN⟩)
end Bamler.MetricFlow.Correspondence
