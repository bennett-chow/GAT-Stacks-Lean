/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.AngularLink
import RicciFlow.Geometry.Metric.EuclideanCone.LinkConvergence
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedUniformCovers
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.UniformCoversFromEventual

/-! Pointed precompactness of the ambient cones supplies compactness of the angular links. -/

noncomputable section

open Set Filter WithLp GromovHausdorff
open scoped Topology

namespace Metric

/-- Transfer pointed convergence across exact isometries on the varying source spaces. -/
theorem TendstoPointedGromovHausdorff.map_source_isometryEquiv
    {X Y : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)] {o : ∀ i, X i}
    {A : Type*} [MetricSpace A] {p : A} (h : TendstoPointedGromovHausdorff X o p)
    (e : ∀ i, Y i ≃ᵢ X i) {b : ∀ i, Y i} (hb : ∀ i, e i (b i) = o i) :
    TendstoPointedGromovHausdorff Y b p := by
  intro R hR ε hε
  filter_upwards [h R hR ε hε] with i hi
  obtain ⟨f, h₀, hd, hn⟩ := hi
  let j : ball (b i) R → ball (o i) R := fun x =>
    ⟨e i x, by rw [mem_ball, ← hb i, (e i).dist_eq]; exact x.property⟩
  refine ⟨f ∘ j, ?_, ?_, ?_⟩
  · exact (congrArg f (Subtype.ext (hb i))).trans h₀
  · intro x y
    have hh := hd (j x) (j y)
    change |dist (f (j x)) (f (j y)) - dist (e i x) (e i y)| ≤ ε at hh
    rwa [(e i).dist_eq] at hh
  · intro y hy
    obtain ⟨x, hx⟩ := hn y hy
    have hm : (e i).symm x ∈ ball (b i) R := by
      rw [mem_ball, ← (e i).dist_eq, (e i).apply_symm_apply, hb i]; exact x.property
    refine ⟨⟨(e i).symm x, hm⟩, ?_⟩
    have he : j ⟨(e i).symm x, hm⟩ = x := Subtype.ext ((e i).apply_symm_apply _)
    simpa only [Function.comp_apply, he] using hx

namespace SplitCone

variable {Z : Type*} [MetricSpace Z]

/-- Each occupied covering ball on the unit section contributes a single link point. -/
theorem exists_link_cover_of_unit_ball_cover (k : ℕ) {r : ℝ}
    (s : Finset (closedBall (vertex : SplitCone k Z) 1))
    (hs : ∀ x : closedBall (vertex : SplitCone k Z) 1, ∃ a ∈ s, dist x a < r) :
    ∃ t : Finset (AngularLink Z), t.card ≤ s.card ∧
      ∀ z, ∃ w ∈ t, dist z w < Real.pi * r := by
  classical
  let f (z : AngularLink Z) : closedBall (vertex : SplitCone k Z) 1 :=
    ⟨unitDirection k z, (dist_unitDirection_vertex k z).le⟩
  let J := s.filter (fun a => ∃ z, dist (f z) a < r)
  let pick (a : {x // x ∈ J}) : AngularLink Z := Classical.choose ((Finset.mem_filter.mp a.2).2)
  have hp (a : {x // x ∈ J}) : dist (f (pick a)) a.val < r :=
    Classical.choose_spec ((Finset.mem_filter.mp a.2).2)
  refine ⟨J.attach.image pick, Finset.card_image_le.trans
    ((Finset.card_attach (s := J)).le.trans (Finset.card_filter_le _ _)), fun z => ?_⟩
  obtain ⟨a, ha, hz⟩ := hs (f z)
  let j : {x // x ∈ J} := ⟨a, Finset.mem_filter.mpr ⟨ha, z, hz⟩⟩
  refine ⟨pick j, Finset.mem_image.mpr ⟨j, Finset.mem_attach _ _, rfl⟩, ?_⟩
  have ht := dist_triangle_right (f z) (f (pick j)) a
  have hnear : dist (unitDirection k z) (unitDirection k (pick j)) < r + r :=
    ht.trans_lt (add_lt_add hz (hp j))
  refine (angular_dist_le_unitDirection k z (pick j)).trans_lt ?_
  calc
    _ < Real.pi / 2 * (r + r) := mul_lt_mul_of_pos_left hnear (by positivity)
    _ = _ := by ring

/-- Compactness of the original closed unit balls controls the truncated links uniformly. -/
theorem exists_tendsto_link_subseq_of_pointed_limit (k : ℕ) (Z : ℕ → Type*)
    [∀ i, MetricSpace (Z i)] [∀ i, CompactSpace (Z i)] [∀ i, Nonempty (Z i)]
    {X : Type*} [MetricSpace X] [ProperSpace X] {p : X}
    (h : TendstoPointedGromovHausdorff (fun i => SplitCone k (Z i)) (fun _ => vertex) p) :
    ∃ (a : GHSpace) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun i => toGHSpace (AngularLink (Z (φ i)))) atTop (𝓝 a) := by
  let u (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hnet (n : ℕ) : ∃ K, ∀ i, ∃ t : Finset (AngularLink (Z i)), t.card ≤ K ∧
      ∀ z, ∃ w ∈ t, dist z w < u n := by
    let r := u n / Real.pi
    have hr : 0 < r := by dsimp [r, u]; positivity
    obtain ⟨K, hK⟩ := exists_uniform_closedBall_cover_bound_of_eventually
      (fun i => SplitCone k (Z i)) (fun _ => vertex) hr
      (h.eventually_closedBall_finset_covers (R := 1) zero_le_one hr)
    refine ⟨K, fun i => ?_⟩
    obtain ⟨s, hs, hcover⟩ := hK i
    obtain ⟨t, ht, hn⟩ := exists_link_cover_of_unit_ball_cover k s hcover
    refine ⟨t, ht.trans hs, ?_⟩
    have he : Real.pi * r = u n := by dsimp [r]; field_simp
    simpa only [he] using hn
  choose K hK using hnet
  exact exists_tendsto_subseq_toGHSpace_of_finset_covers (fun i => AngularLink (Z i))
    hu (fun _ => AngularLink.diam_le_pi) (fun i n => hK n i)

end SplitCone
end Metric
