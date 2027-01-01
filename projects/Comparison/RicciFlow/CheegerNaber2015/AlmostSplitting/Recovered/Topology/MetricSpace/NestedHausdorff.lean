/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.HausdorffGraph

/-! Compatible maps between nested compact Hausdorff realizations. -/

noncomputable section
open Set Metric Filter TopologicalSpace
open scoped Topology
namespace Metric

/-- Original nested source inclusions induce an isometry into the actual larger compact limit. -/
theorem exists_isometry_subseq_of_nested_compact_realizations
    (X Y : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)] [∀ n, PseudoMetricSpace (Y n)]
    [∀ n, CompactSpace (X n)] [∀ n, Nonempty (X n)]
    [∀ n, CompactSpace (Y n)] [∀ n, Nonempty (Y n)]
    {A B : Type*} [MetricSpace A] [MetricSpace B] [CompactSpace A] [CompactSpace B]
    (i : ∀ n, X n → Y n) (hi : ∀ n, Isometry (i n))
    (e : ∀ n, X n → A) (f : ∀ n, Y n → B)
    (he : ∀ n, Isometry (e n)) (hf : ∀ n, Isometry (f n))
    (L : NonemptyCompacts A) (K : NonemptyCompacts B)
    (hL : Tendsto (fun n => hausdorffDist (range (e n)) (L : Set A)) atTop (𝓝 0))
    (hK : Tendsto (fun n => hausdorffDist (range (f n)) (K : Set B)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ j : L → K, Isometry j ∧
      Tendsto (fun n => hausdorffDist
        (range fun x => (e (φ n) x, f (φ n) (i (φ n) x)))
        (range fun x : L => ((x : A), (j x : B)))) atTop (𝓝 0) ∧
      ∀ (x : ∀ n, X (φ n)) (z : L),
        Tendsto (fun n => e (φ n) (x n)) atTop (𝓝 (z : A)) →
        Tendsto (fun n => f (φ n) (i (φ n) (x n))) atTop (𝓝 (j z : B)) := by
  obtain ⟨φ, hφ, j, hj, hgraph, hmove⟩ := exists_isometry_subseq_of_compact_realizations
    X e (fun n => f n ∘ i n) he (fun n => (hf n).comp (hi n)) L hL
  let ks : ℕ → NonemptyCompacts B := fun n =>
    ⟨⟨range (f (φ n)), isCompact_range (hf (φ n)).continuous⟩, range_nonempty _⟩
  have hk : Tendsto ks atTop (𝓝 K) :=
    tendsto_iff_dist_tendsto_zero.mpr (hK.comp hφ.tendsto_atTop)
  have hlanding (z : L) : j z ∈ K := by
    obtain ⟨x, hx⟩ := ContinuousMap.exists_source_tendsto_of_hausdorffDist
      (fun n => X (φ n)) (fun n => ⟨e (φ n), (he (φ n)).continuous⟩)
      (hL.comp hφ.tendsto_atTop) z.property
    exact NonemptyCompacts.mem_of_tendsto_of_eventually_mem hk (hmove x z hx)
      (Eventually.of_forall fun n => mem_range_self (i (φ n) (x n)))
  let j' : L → K := fun z => ⟨j z, hlanding z⟩
  have hj' : Isometry j' := fun x y => hj x y
  exact ⟨φ, hφ, j', hj', hgraph, hmove⟩
end Metric
