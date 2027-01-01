/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceCountableStrictRows
import RicciFlow.Bamler.MetricFlow.CorrespondenceIdentityRowCauchy
/-! # Simultaneous Cauchy rows at all ordered time pairs -/
universe u v w
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory
  Set Filter TopologicalSpace Bamler
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
/-- One actual subsequence makes ALL backward rows Cauchy for countably many
ordered time pairs, including equal-time identities, simultaneously at all supported
terminal points and along every actual approximating sequence. -/
theorem exists_subseq_cauchy_rows_countable_ordered
    {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A : Set ℝ}
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    {ι : Type w} [Countable ι] (s t : ι → A)
    [∀ k, CompleteSpace (C.Space (s k))] [∀ k, SeparableSpace (C.Space (s k))]
    [∀ k, SeparableSpace (C.Space (t k))]
    (hs : ∀ k n, (s k : ℝ) ∈ C.times n) (ht : ∀ k n, (t k : ℝ) ∈ C.times n)
    (hst : ∀ k, s k ≤ t k) {H : NNReal} (hH : ∀ n, (F n).IsHConcentrated H)
    (ρs : ∀ k, ProbabilityMeasure (C.Space (s k)))
    (ρt : ∀ k, ProbabilityMeasure (C.Space (t k)))
    (hρs : ∀ k, Tendsto (fun n => ((μ n).probability ⟨s k, C.subset_domain n (hs k n)⟩).map
      (C.embedding n ⟨s k, hs k n⟩)) atTop (𝓝 (ρs k)))
    (hρt : ∀ k, Tendsto (fun n => ((μ n).probability ⟨t k, C.subset_domain n (ht k n)⟩).map
      (C.embedding n ⟨t k, ht k n⟩)) atTop (𝓝 (ρt k))) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ k (x : (ρt k : Measure (C.Space (t k))).support)
      (yn : ∀ n, (F (κ n)).Slice ⟨t k, C.subset_domain (κ n) (ht k (κ n))⟩),
      Tendsto (fun n => C.embedding (κ n) ⟨t k, ht k (κ n)⟩ (yn n))
        atTop (𝓝 (x : C.Space (t k))) →
      CauchySeq (fun n => WassersteinOne.ofProbabilityMeasure (X := C.Space (s k))
        (((F (κ n)).kernelProbability ⟨s k, C.subset_domain (κ n) (hs k (κ n))⟩
          ⟨t k, C.subset_domain (κ n) (ht k (κ n))⟩ (hst k) (yn n)).map
            (C.embedding (κ n) ⟨s k, hs k (κ n)⟩))) := by
  let K := {k : ι // s k < t k}
  obtain ⟨κ, hκ, hc⟩ := C.exists_subseq_cauchy_rows_countable μ
    (fun k : K => s k) (fun k : K => t k)
    (fun k n => hs k n) (fun k n => ht k n) (fun k => k.property) hH
    (fun k => ρs k) (fun k => ρt k) (fun k => hρs k) (fun k => hρt k)
  refine ⟨κ, hκ, ?_⟩
  intro k x yn hyn
  by_cases h : s k < t k
  · exact hc ⟨k, h⟩ x yn hyn
  · let : CompleteSpace ((C.reindex κ).Space (s k)) :=
      inferInstanceAs (CompleteSpace (C.Space (s k)))
    let : SeparableSpace ((C.reindex κ).Space (s k)) :=
      inferInstanceAs (SeparableSpace (C.Space (s k)))
    exact (C.reindex κ).cauchySeq_mapped_kernel_of_equal_times (s k) (t k)
      (fun n => hs k (κ n)) (fun n => ht k (κ n)) (hst k)
      (le_antisymm (hst k) (le_of_not_gt h)) yn hyn
end Bamler.MetricFlow.Correspondence
