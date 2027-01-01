/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.NestedHausdorff

/-! Strict interior balls are captured by the original limiting graph.
This retains the radius buffer in Burago--Burago--Ivanov, Section 8.1. -/

noncomputable section
open Set Metric Filter TopologicalSpace
open scoped Topology
namespace Metric

/-- A source interior-ball inclusion passes to the map determined by the joint graphs. -/
theorem ball_inter_subset_range_of_compact_graphs
    (X Y : ℕ → Type*) [∀ n, TopologicalSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)] [∀ n, MetricSpace (Y n)] [∀ n, CompactSpace (Y n)]
    [∀ n, Nonempty (Y n)]
    {A B : Type*} [MetricSpace A] [CompactSpace A] [MetricSpace B]
    (i : ∀ n, X n → Y n) (hi : ∀ n, Continuous (i n))
    (e : ∀ n, X n → A) (he : ∀ n, Continuous (e n))
    (f : ∀ n, Y n → B) (hf : ∀ n, Isometry (f n))
    (L : NonemptyCompacts A) (K : NonemptyCompacts B)
    (j : L → B) (hj : Continuous j)
    (hG : Tendsto (fun n => hausdorffDist
      (range fun x => (e n x, f n (i n x)))
      (range fun x : L => ((x : A), j x))) atTop (𝓝 0))
    (hK : Tendsto (fun n => hausdorffDist (range (f n)) (K : Set B)) atTop (𝓝 0))
    (o : ∀ n, Y n) (p : B) (hp : Tendsto (fun n => f n (o n)) atTop (𝓝 p))
    (s : ℝ) (hcover : ∀ n, ball (o n) s ⊆ range (i n)) :
    ball p s ∩ (K : Set B) ⊆ range j := by
  classical
  rintro w ⟨hw, hwK⟩
  obtain ⟨y, hy⟩ := ContinuousMap.exists_source_tendsto_of_hausdorffDist
    Y (fun n => ⟨f n, (hf n).continuous⟩) hK hwK
  change Tendsto (fun n => f n (y n)) atTop (𝓝 w) at hy
  have hdist : Tendsto (fun n => dist (y n) (o n)) atTop (𝓝 (dist w p)) := by
    exact (hy.dist hp).congr fun n => (hf n).dist_eq _ _
  have hyin : ∀ᶠ n in atTop, y n ∈ range (i n) := by
    filter_upwards [hdist.eventually (gt_mem_nhds hw)] with n hn
    exact hcover n hn
  let x (n : ℕ) : X n := if h : y n ∈ range (i n) then h.choose else Classical.choice inferInstance
  have hx : ∀ᶠ n in atTop, i n (x n) = y n := by
    filter_upwards [hyin] with n hn
    simp only [x, dite_eq_left hn]
    exact hn.choose_spec
  obtain ⟨z, φ, hφ, hz⟩ := CompactSpace.tendsto_subseq (fun n => e n (x n))
  have hsecond : Tendsto (fun n => f (φ n) (i (φ n) (x (φ n)))) atTop (𝓝 w) := by
    apply (hy.comp hφ.tendsto_atTop).congr'
    filter_upwards [hφ.tendsto_atTop.eventually hx] with n hn
    change f (φ n) (y (φ n)) = f (φ n) (i (φ n) (x (φ n)))
    rw [hn]
  let gs (n : ℕ) : NonemptyCompacts (A × B) :=
    ⟨⟨range (fun x => (e n x, f n (i n x))),
      isCompact_range ((he n).prodMk ((hf n).continuous.comp (hi n)))⟩, range_nonempty _⟩
  let G : NonemptyCompacts (A × B) :=
    ⟨⟨range (fun x : L => ((x : A), j x)),
      isCompact_range (continuous_subtype_val.prodMk hj)⟩, range_nonempty _⟩
  have hgs : Tendsto (fun n => gs (φ n)) atTop (𝓝 G) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact hG.comp hφ.tendsto_atTop
  have hmem : (z, w) ∈ G := NonemptyCompacts.mem_of_tendsto_of_eventually_mem
    hgs (hz.prodMk_nhds hsecond)
    (Eventually.of_forall fun n => mem_range_self (x (φ n)))
  obtain ⟨v, hv⟩ := hmem
  exact ⟨v, congrArg Prod.snd hv⟩
end Metric
