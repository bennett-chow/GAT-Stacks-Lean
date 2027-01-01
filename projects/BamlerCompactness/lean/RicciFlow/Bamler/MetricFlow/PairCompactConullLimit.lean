/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairCompactExhaustionCauchy
import RicciFlow.Bamler.MetricFlow.PairIncreasingConcentration
import RicciFlow.Bamler.MetricFlow.PairIntrinsicWithin
import RicciFlow.Bamler.MetricFlow.PairMeanDistanceConvergence
import RicciFlow.Bamler.MetricFlow.PairMeanSelection
import RicciFlow.Bamler.MetricFlow.PairProbabilityStability
import RicciFlow.MeasureTheory.Measure.CompactContinuityExhaustion
/-! # Actual concentrated conull compactness limits with exact mean identification -/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
universe u
/-- On a finite-volume interval bounded above, actual fully controlled pairs
have ONE strict subsequence and ONE concentrated conull limit retaining ANY
prescribed countable set and EVERY discontinuity of the selected mean limit D.
The actual limit has mean exactly D and the original affine variance bound.
ONE complete separable correspondence realizes convergence on all stages of
a produced compact continuity exhaustion. Full all-times compactness is not asserted. -/
theorem exists_conull_subsequence_limit_with_mean_of_full_bounds
    {I S : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hI : OrdConnected I) (hbounded : BddAbove I) (hvol : volume I ≠ ∞)
    (hS : S.Countable) (hSI : S ⊆ I) (hr : 0 < r)
    (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ℕ → MetricFlowPair.{u} I) (hP : ∀ n, (P n).CompactnessBounds I H V b r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : I → ℝ,
      (∀ t : I, Tendsto (fun n => (P (φ n)).conjugate.meanDistance
        ⟨t, (hP (φ n)).fully t.2⟩) atTop (𝓝 (D t))) ∧
      (∀ t, 0 ≤ D t ∧ D t ≤ Real.sqrt ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup I - t))) ∧
      (∀ s t : I, s ≤ t → D s ≤ D t + Real.sqrt ((H : ℝ) * ((t : ℝ) - s))) ∧
      {t | ¬ ContinuousAt D t}.Countable ∧
      ∃ K : ℕ → Set ℝ, Monotone K ∧
        (∀ n, IsCompact (K n) ∧ K n ⊆ I ∧ ContinuousOn D {t | (t : ℝ) ∈ K n}) ∧
        Tendsto (fun n => volume (I \ K n)) atTop (𝓝 0) ∧
        S ∪ ((↑) '' {t | ¬ ContinuousAt D t}) ⊆ ⋃ k, K k ∧
        ∃ Q : MetricFlowPair.{u} I, Q.times = ⋃ k, K k ∧ Q.flow.IsHConcentrated H ∧
          (∀ t, Q.conjugate.variance t ≤
            ENNReal.ofReal ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup I - t))) ∧
          (∀ t, Q.conjugate.meanDistance t = D ⟨t, Q.subset t.2⟩) ∧
          ∃ C : MetricFlow.Correspondence.{u, u}
            (fun o => (sequenceFamily (P ∘ φ) Q o).flow) I,
            (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
            (∀ n, C.times (some n) = (P (φ n)).times) ∧ C.times none = Q.times ∧
            ∀ k, ConvergesWithin (sequenceFamily (P ∘ φ) Q) C (K k) := by
  obtain ⟨α, hα, D, hlim, hDb, hDm, hDc⟩ :=
    exists_subseq_tendsto_mean_of_compactnessBounds hI hbounded P hP
  let T : Set ℝ := S ∪ ((↑) '' {t | ¬ ContinuousAt D t})
  have hT : T.Countable := hS.union (hDc.image _)
  have hTI : T ⊆ I := union_subset hSI (by rintro _ ⟨t, _, rfl⟩; exact t.2)
  obtain ⟨K, hKmono, hK, hKv, hnull, hTK⟩ :=
    MeasureTheory.exists_compact_continuity_conull_containing_countable
      hI.measurableSet hvol D hDc hT hTI
  obtain ⟨β, hβ, hc⟩ := exists_subsequence_cauchy_of_compact_continuity_exhaustion
    hI hbounded hr hb (P ∘ α) (fun n => hP (α n)) D hlim K hKmono hK hKv
  obtain ⟨Q, hQ, hQH, C, hcomp, hsep, ht, hnone, hconv⟩ :=
    exists_concentrated_limit_of_increasing_cauchy_conull (P ∘ α ∘ β) K hKmono hnull hc
      (fun n => (hP (α (β n))).concentrated)
  let := hsep
  have hQv (t : Q.times) : Q.conjugate.variance t ≤
      ENNReal.ofReal ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup I - t)) := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hQ.subset t.2)
    exact (hconv k).variance_le t hk (fun n ht =>
      (hP (α (β n))).variance_le hI hbounded ⟨t, ht⟩)
  have hQm (t : Q.times) : Q.conjugate.meanDistance t = D ⟨t, Q.subset t.2⟩ := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hQ.subset t.2)
    have htP (n : ℕ) : (t : ℝ) ∈ (P (α (β n))).times :=
      (hP (α (β n))).fully (Q.subset t.2)
    have hp (n : ℕ) := metricMeanDistance_ne_top_of_metricVariance_ne_top
      ((P (α (β n))).conjugate.probability ⟨t, htP n⟩ :
        Measure ((P (α (β n))).flow.Slice ⟨t, htP n⟩))
      ((P (α (β n))).conjugate.probability ⟨t, htP n⟩)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((hP (α (β n))).variance_le hI hbounded ⟨t, htP n⟩))
    have hq := metricMeanDistance_ne_top_of_metricVariance_ne_top
      (Q.conjugate.probability t : Measure (Q.flow.Slice t)) (Q.conjugate.probability t)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hQv t))
    exact tendsto_nhds_unique
      (tendsto_meanDistance_of_tendsto_fDistance (P ∘ α ∘ β) Q
        (hconv k).tendsto_fDistance t hk htP hp hq)
      ((hlim ⟨t, Q.subset t.2⟩).comp hβ.tendsto_atTop)
  exact ⟨α ∘ β, hα.comp hβ, D, fun t => (hlim t).comp hβ.tendsto_atTop,
    hDb, hDm, hDc, K, hKmono, hK, hKv, hTK, Q, hQ, hQH, hQv, hQm, C, hcomp, hsep, ht, hnone, hconv⟩
end Bamler.MetricFlowPair
