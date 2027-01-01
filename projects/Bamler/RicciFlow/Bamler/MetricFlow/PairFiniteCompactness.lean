/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairCompactnessFullIsometry
import Mathlib.Topology.Sequences
import RicciFlow.Bamler.MetricFlow.PairCompactSliceControl
import RicciFlow.Bamler.MetricFlow.FiniteCorrespondenceCompactness
/-! # Full journal Lemma 7.10 -/
universe u v w q a
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
/-- Journal Lemma7.10: fully defined controlled metric-flow pairs have a subsequence
uniformly Cauchy over every prescribed finite time set in ONE actual complete
separable correspondence fully defined on that set. -/
theorem exists_finite_correspondence_cauchy_of_compactnessBounds
    {I A : Set ℝ} (hI : OrdConnected I) (hbounded : BddAbove I)
    [Finite A] (hAI : A ⊆ I) (P : ℕ → MetricFlowPair.{u} I)
    {H V : NNReal} {b : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hb : ∀ ε ∈ Ioc (0 : ℝ) 1, 0 < b ε)
    (hP : ∀ n, (P n).CompactnessBounds I H V b r) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ C : MetricFlow.Correspondence.{u, u} (fun n => (P (κ n)).flow) A,
        (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
        (∀ n, C.times n = A) ∧ ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
          C.fDistanceWithin i j (P (κ i)).conjugate (P (κ j)).conjugate A ≤
            ENNReal.ofReal ε := by
  classical
  have hex (t : A) := exists_compact_slice_control hI hbounded H V b hr hb ⟨t, hAI t.2⟩
  choose K hK W hcontrol using hex
  let q (n : ℕ) (t : A) : MetricMeasureSpace.{u} :=
    MetricMeasureSpace.ofProbabilityMeasure
      ((P n).conjugate.probability ⟨t, (hP n).fully (hAI t.2)⟩)
  have hq (n : ℕ) : q n ∈ Set.pi univ K := fun t _ => (hcontrol t (P n) (hP n)).1
  obtain ⟨l, _, φ, hφ, hl⟩ := (isCompact_univ_pi hK).isSeqCompact hq
  have hc (t : A) : CauchySeq (fun n => MetricProbabilitySpace.ofProbabilityMeasure
      ((P (φ n)).conjugate.probability ⟨t, (hP (φ n)).fully (hAI t.2)⟩)) := by
    have ht : Tendsto (fun n => q (φ n) t) atTop (𝓝 (l t)) :=
      (continuous_apply t).continuousAt.tendsto.comp hl
    have htC := EMetric.cauchySeq_iff.mp ht.cauchySeq
    apply EMetric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := htC ε hε
    refine ⟨N, ?_⟩
    intro i hi j hj
    exact hN i hi j hj
  obtain ⟨ψ, hψ, C, hcomplete, hsep, htimes, hcauchy⟩ :=
    MetricFlow.exists_finite_correspondence_cauchy_of_slice_cauchy
      (fun n => (P (φ n)).flow) (fun n => (P (φ n)).conjugate)
      (fun n => hAI.trans (hP (φ n)).fully) (fun n => (hP (φ n)).concentrated)
      hc W (fun n t => (hcontrol t (P (φ n)) (hP (φ n))).2)
  exact ⟨φ ∘ ψ, hφ.comp hψ, C, hcomplete, hsep, htimes, hcauchy⟩
end Bamler.MetricFlowPair

namespace Bamler.MetricFlowPair
/-- Full journal Lemma7.10 stated directly for the GIVEN representatives of the
controlled quotient class, constructing actual correspondences for those same flows. -/
theorem exists_finite_correspondence_cauchy_of_mem_compactnessClass
    {I A : Set ℝ} (hI : OrdConnected I) (hbounded : BddAbove I)
    [Finite A] (hAI : A ⊆ I) (P : ℕ → MetricFlowPair.{u} I)
    (hfull : ∀ n, (P n).IsFullyDefinedOn I)
    {H V : NNReal} {b : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hb : ∀ ε ∈ Ioc (0 : ℝ) 1, 0 < b ε)
    (hP : ∀ n, MetricFlowPairSpace.ofPair (P n) (hfull n) ∈
      MetricFlowPairSpace.compactnessClass I I H V b r) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ C : MetricFlow.Correspondence.{u, u} (fun n => (P (κ n)).flow) A,
        (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
        (∀ n, C.times n = A) ∧ ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
          C.fDistanceWithin i j (P (κ i)).conjugate (P (κ j)).conjugate A ≤
            ENNReal.ofReal ε :=
  exists_finite_correspondence_cauchy_of_compactnessBounds hI hbounded hAI P hr hb
    (fun n => (compactnessBounds_iff_mem_full_class (P n) (hfull n) H V b r).mpr (hP n))
end Bamler.MetricFlowPair
