/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.GromovRealization
import Mathlib.Analysis.Normed.Group.Completeness

/-! Countable compact realizations. The finite-cover diagonal follows the compactness
argument in Burago--Burago--Ivanov, A Course in Metric Geometry, Theorem 7.4.15.
A single summable extraction allows actual common ambient realizations for every row. -/

noncomputable section
open Set Metric Filter TopologicalSpace
open scoped Topology
namespace Metric

/-- One extraction has summable successive distances in every countable Cauchy coordinate. -/
theorem exists_subseq_summable_dist_of_countable_cauchySeq
    {X : ℕ → Type*} [∀ m, PseudoMetricSpace (X m)]
    (u : ∀ m, ℕ → X m) (hu : ∀ m, CauchySeq (u m)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ m, Summable (fun n => dist (u m (φ (n + 1))) (u m (φ n))) := by
  have hevent : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ m ∈ Finset.range (k + 1), ∀ r ≥ n,
        dist (u m r) (u m n) < (1 / (2 : ℝ)) ^ k := by
    intro k
    apply (eventually_all_finset (Finset.range (k + 1))).mpr
    intro m _
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hu m) ((1 / (2 : ℝ)) ^ k) (by positivity)
    exact eventually_atTop.mpr ⟨N, fun n hn r hr => hN r (hn.trans hr) n hn⟩
  obtain ⟨φ, hφ, hprop⟩ := extraction_forall_of_eventually hevent
  refine ⟨φ, hφ, fun m => summable_geometric_two.of_norm_bounded_eventually_nat ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  have hh := hprop n m (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hn))
    (φ (n + 1)) (hφ.monotone (Nat.le_succ n))
  simpa only [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using hh.le
end Metric

namespace GromovHausdorff

/-- Countably many uniformly covered compact families have actual realizations on one
subsequence. -/
theorem exists_countable_compact_realizations_subseq_of_finset_covers
    (X : ℕ → ℕ → Type*) [∀ m i, MetricSpace (X m i)]
    [∀ m i, CompactSpace (X m i)] [∀ m i, Nonempty (X m i)]
    {C : ℕ → ℝ} {u : ℕ → ℝ} {K : ℕ → ℕ → ℕ}
    (hu : Tendsto u atTop (𝓝 0))
    (hdiam : ∀ m i, diam (univ : Set (X m i)) ≤ C m)
    (hcover : ∀ m i n, ∃ s : Finset (X m i), s.card ≤ K m n ∧
      ∀ y : X m i, ∃ x ∈ s, dist y x < u n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ m, ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z)
        (e : ∀ n, X m (φ n) → Z), (∀ n, Isometry (e n)) ∧
        ∃ L : NonemptyCompacts Z,
          Tendsto (fun n => hausdorffDist (range (e n)) (L : Set Z)) atTop (𝓝 0) := by
  have hc (m : ℕ) : IsCompact (closure (range fun i => toGHSpace (X m i))) :=
    (totallyBounded_range_toGHSpace_of_finset_covers (X m) hu (hdiam m) (hcover m)).closure
      |>.isCompact_of_isClosed isClosed_closure
  obtain ⟨p, _, σ, hσ, ht⟩ := (isCompact_pi_infinite hc).tendsto_subseq
    (fun i m => subset_closure (mem_range_self i))
  obtain ⟨ψ, hψ, hsum⟩ := Metric.exists_subseq_summable_dist_of_countable_cauchySeq
    (fun m i => toGHSpace (X m (σ i)))
    (fun m => ((tendsto_pi_nhds.mp ht) m).cauchySeq)
  refine ⟨σ ∘ ψ, hσ.comp hψ, fun m => ?_⟩
  apply exists_compact_realization_of_summable_ghDist (fun n => X m (σ (ψ n)))
  simpa only [ghDist, dist_comm] using hsum m
end GromovHausdorff
