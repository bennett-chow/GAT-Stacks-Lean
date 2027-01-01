/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.LinkStability
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.GromovPrecompact

/-! Compact GH convergence of links gives pointed convergence of the entire split cones. -/

noncomputable section

open Set Filter GromovHausdorff
open scoped Topology

namespace Metric.SplitCone

/-- The approximating maps fix the vertex and preserve its distance to every input point. -/
theorem tendstoPointedGromovHausdorff_of_link_ghDist (k : ℕ) (Z : ℕ → Type*) (W : Type*)
    [∀ i, MetricSpace (Z i)] [∀ i, CompactSpace (Z i)] [∀ i, Nonempty (Z i)]
    [MetricSpace W] [CompactSpace W] [Nonempty W]
    (h : Tendsto (fun i => ghDist (Z i) W) atTop (𝓝 0)) :
    TendstoPointedGromovHausdorff (fun i => SplitCone k (Z i)) (fun _ => vertex)
      (vertex : SplitCone k W) := by
  intro R hR ε hε
  let d := ε / (2 * R)
  have hd : 0 < d := by dsimp [d]; positivity
  have he : R * (2 * d) = ε := by dsimp [d]; field_simp
  filter_upwards [h.eventually_lt_const hd] with i hi
  obtain ⟨f, hf, hden⟩ := exists_approximation_of_ghDist_lt hi
  refine ⟨fun x => mapLink f x.val, rfl, ?_, ?_⟩
  · intro x y
    refine (abs_dist_mapLink_sub_le f (by positivity) hf x.val y.val).trans ?_
    rw [← he]
    exact mul_le_mul_of_nonneg_right y.property.le (by positivity)
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := exists_mapLink_near (k := k) f (by positivity) hden y
    have hyr : dist y vertex < R := (show dist y vertex < R - ε from hy).trans (by linarith)
    refine ⟨⟨x, hx.trans_lt hyr⟩, hxy.trans ?_⟩
    rw [← he]
    exact mul_le_mul_of_nonneg_right hyr.le (by positivity)

/-- Uniform finite covers of bounded compact links produce a subsequential limit which
is itself a split cone with the original Euclidean rank and a compact link. -/
theorem exists_splitCone_subseq_of_link_covers (k : ℕ) (Z : ℕ → Type*)
    [∀ i, MetricSpace (Z i)] [∀ i, CompactSpace (Z i)] [∀ i, Nonempty (Z i)]
    {C : ℝ} {u : ℕ → ℝ} {K : ℕ → ℕ} (hu : Tendsto u atTop (𝓝 0))
    (hdiam : ∀ i, diam (univ : Set (Z i)) ≤ C)
    (hc : ∀ i n, ∃ s : Finset (Z i), s.card ≤ K n ∧
      ∀ z : Z i, ∃ w ∈ s, dist z w < u n) :
    ∃ (p : GHSpace) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoPointedGromovHausdorff (fun j => SplitCone k (Z (φ j))) (fun _ => vertex)
        (vertex : SplitCone k p.Rep) := by
  obtain ⟨p, φ, hφ, h⟩ := exists_tendsto_subseq_toGHSpace_of_finset_covers Z hu hdiam hc
  refine ⟨p, φ, hφ, tendstoPointedGromovHausdorff_of_link_ghDist _ _ _ ?_⟩
  simpa only [ghDist, p.toGHSpace_rep, dist_self] using h.dist (tendsto_const_nhds (x := p))

end Metric.SplitCone
