/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairCompactConullLimit
import RicciFlow.Bamler.MetricFlow.PairConvergenceRealization
import RicciFlow.Bamler.MetricFlow.PairPrescribedMeanRepresentative
import RicciFlow.MeasureTheory.Measure.ConullRightLimitTop
/-!
# An actual all-times controlled limit on a fixed finite-volume interval

Let `I` be an interval bounded above with finite volume and let `P n` be the ORIGINAL actual
pairs, fully defined on `I` and satisfying the exact controlled bounds of journal
Definition 7.1 with fixed `H, V, b, r`. For any countable `S ⊆ I`, one strict subsequence
and one actual pair `Q` with `Q.times = I` are constructed. Precisely:

* the original means converge to a limit `D` at EVERY time of `I`, with the selected bound
  and square-root-time modulus, and the discontinuities of `D` are countable;
* an increasing compact continuity exhaustion `K` of `I` with vanishing complement volume
  retains `S`, the supremum of `I` when it is an interval point, every rational time of `I`
  and every discontinuity of `D`; `I` lies in the right-limit closure of `⋃ k, K k`;
* `Q` is defined at EVERY time of `I`, satisfies the exact Definition 7.1 bounds
  `Q.CompactnessBounds I H V b r` (terminal metric-measure bound or left-limit variance
  bound), the affine variance bound at every time, and has actual real mean distance
  EXACTLY `D` at every time;
* `Q` is time continuous at a time exactly when `D` is continuous there (Theorem 4.9); in
  particular at every time outside `⋃ k, K k`;
* ONE complete separable correspondence of the actual original subsequence and `Q`, embedding
  every original actual domain and all of `I` for the limit, realizes Definition 6.1
  convergence retaining EVERY stage `K k`. The original pairs, their kernels and their
  distinguished probabilities are used unchanged.

The proof applies the accepted conull producer
`Bamler.MetricFlowPair.exists_conull_subsequence_limit_with_mean_of_full_bounds` to the
enlarged countable set, fills every missing time by the actual future completion with
prescribed mean (`Bamler.MetricFlowPair.exists_full_representative_with_prescribed_mean`),
transports each retained-stage intrinsic convergence across the actual isometry and
recovers ONE correspondence by the increasing form of Theorem 6.5. The controlled bounds are
derived separately: the terminal bound passes through convergence at a stage retaining the
supremum, and the left-limit bound comes from the transferred affine variance bound.

Honest boundary. The union `⋃ k, K k` is only conull: it is NOT asserted to equal `I` (by
the Baire obstruction recorded in the handoff no compact continuity family need cover `I`).
No convergence is claimed at the newly added times outside `⋃ k, K k`, nor uniformly on
arbitrary compact sets on which `D` or the limit restriction is continuous. Those are the
next Section 7 obligations (handoff queue item 2), as are varying intervals and uniqueness.

This module completes the assembly described in main Codex's Section 7 WIP handoff
(project notes); its WIP inputs were promoted, originally
unaccepted, independently re-elaborated and gated in `FutureCompletionMean`,
`ConullRightLimitTop`, `FutureContinuityRestrict` and `PairPrescribedMeanRepresentative`.
-/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
universe u

/-- On a finite-volume interval bounded above, actual fully controlled pairs have ONE
strict subsequence and ONE actual limit pair defined at EVERY time, with the exact
Definition 7.1 bounds and actual mean exactly the pointwise limit `D` of the original means.
The limit is time continuous exactly where `D` is continuous. ONE complete separable
correspondence realizes convergence on every stage of a compact continuity exhaustion whose
conull union retains `S`, the retained supremum, all rational times and every discontinuity
of `D`. Convergence at the other times and on arbitrary compact continuity sets is NOT
asserted, nor is the union of the stages asserted to be the whole interval. -/
theorem exists_alltime_subsequence_limit_with_mean_of_full_bounds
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
        S ∪ (I ∩ {sSup I}) ∪ (I ∩ range ((↑) : ℚ → ℝ)) ∪
          ((↑) '' {t | ¬ ContinuousAt D t}) ⊆ ⋃ k, K k ∧
        I ⊆ rightLimitClosure (⋃ k, K k) ∧
        ∃ Q : MetricFlowPair.{u} I, Q.times = I ∧ Q.CompactnessBounds I H V b r ∧
          (∀ t, Q.conjugate.variance t ≤
            ENNReal.ofReal ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup I - t))) ∧
          (∀ t, Q.conjugate.meanDistance t = D ⟨t, Q.subset t.2⟩) ∧
          (∀ t : Q.times, Q.flow.IsTimeContinuousAt t ↔ ContinuousAt D ⟨t, Q.subset t.2⟩) ∧
          ∃ C : MetricFlow.Correspondence.{u, u}
            (fun o => (sequenceFamily (P ∘ φ) Q o).flow) I,
            (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
            (∀ n, C.times (some n) = (P (φ n)).times) ∧ C.times none = I ∧
            ∀ k, ConvergesWithin (sequenceFamily (P ∘ φ) Q) C (K k) := by
  let S' : Set ℝ := S ∪ (I ∩ {sSup I}) ∪ (I ∩ range ((↑) : ℚ → ℝ))
  have hS' : S'.Countable :=
    (hS.union ((countable_singleton _).mono inter_subset_right)).union
      ((countable_range _).mono inter_subset_right)
  have hS'I : S' ⊆ I := union_subset (union_subset hSI inter_subset_left) inter_subset_left
  obtain ⟨φ, hφ, D, hlim, hDb, hDm, hDc, K, hKmono, hK, hKv, hret, Q₀, hQ₀, hQ₀H, hQ₀v, hQ₀m,
      C₀, _, _, _, _, hconv₀⟩ :=
    exists_conull_subsequence_limit_with_mean_of_full_bounds hI hbounded hvol hS' hS'I hr hb P hP
  have hnull : volume (I \ ⋃ k, K k) = 0 := hQ₀ ▸ Q₀.null_compl
  have htop (hT : sSup I ∈ I) : sSup I ∈ ⋃ k, K k :=
    hret (Or.inl (Or.inl (Or.inr ⟨hT, rfl⟩)))
  have hIC : I ⊆ rightLimitClosure (⋃ k, K k) :=
    hI.subset_rightLimitClosure_of_conull_of_top_retained hbounded hnull htop
  have hfin₀ (t : Q₀.times) : Q₀.conjugate.variance t ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hQ₀v t)
  have hDnew (t : I) (ht : (t : ℝ) ∉ Q₀.times) : ContinuousAt D t := by
    by_contra hc
    exact ht (hQ₀ ▸ hret (Or.inr ⟨t, hc, rfl⟩))
  obtain ⟨Q, hQ, hQH, -, hQm, -, hQc, hQv, e, he⟩ :=
    Q₀.exists_full_representative_with_prescribed_mean hQ₀H (hQ₀ ▸ hIC) hfin₀ D hQ₀m hDnew
  have hlimQ (k : ℕ) : Tendsto (fun n => fDistance (P (φ n)) Q (K k)) atTop (𝓝 0) := by
    have hk : e.IsFullyDefinedOn (K k) := fun t ht => he (hQ₀ ▸ mem_iUnion_of_mem k ht)
    simpa only [Function.comp_apply, e.fDistance_eq_right hk] using (hconv₀ k).tendsto_fDistance
  obtain ⟨C, hCc, hCs, hCt, hCn, hconv⟩ :=
    exists_convergesWithin_increasing (P ∘ φ) Q K hKmono hlimQ
  have hB : 0 ≤ (V : ℝ) * r ^ 2 := mul_nonneg V.property (sq_nonneg r)
  have hQb : Q.CompactnessBounds I H V b r := by
    refine ⟨hQ.symm.subset, hQH, fun hT => ?_, fun _ => ?_⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.mp (htop hT)
      let := hCc
      let := hCs
      exact (hconv k).hasVarianceMassBounds ⟨sSup I, hQ.symm.subset hT⟩ hk
        (fun n _ => (hP (φ n)).terminal hT)
    · exact Q.conjugate.leftVarianceLimsup_le_of_variance_bound
        (hQv (sSup I) _ hB (fun t _ => hQ₀v t))
  exact ⟨φ, hφ, D, hlim, hDb, hDm, hDc, K, hKmono, hK, hKv, hret, hIC, Q, hQ, hQb,
    fun t => hQb.variance_le hI hbounded t, hQm, hQc, C, hCc, hCs, hCt, hCn.trans hQ, hconv⟩
end Bamler.MetricFlowPair
