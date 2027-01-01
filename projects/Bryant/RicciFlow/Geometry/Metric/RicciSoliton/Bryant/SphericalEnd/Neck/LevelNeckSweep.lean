/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.SphericalCollarSides
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.TrimmedSides
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.LevelCap
import DifferentialGeometry.Topology.Ends.ComplementComponents

/-!
# Coverage of a one-ended space by potential-level cylindrical necks

This is the topological exhaustion step following the construction of geometric
necks in Proposition 3.8 of Bamler–Chow–Deng–Ma–Zhang. The hypotheses concern the
chart inclusions, scalar estimates, level condition and concentration-ball
overlap, individually. The middle sections are proved to separate; one-endedness
then distinguishes their relatively compact sides. A potential extremum marks
the sides consistently. Both the smooth and orbifold centered-chart formulas
for this marker are in `Neck.LevelCap`.
-/

open Set Filter Metric Function Topology
open scoped Topology
open DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Topology
noncomputable section

namespace BryantBlueprint.SphericalEnd

variable {X T : Type*} [MetricSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
  [NoncompactSpace X] [TopologicalSpace T] [PreconnectedSpace T]

/-- The bicollar of the central section of an open spherical neck chart. -/
def levelNeckCollar (e : RoundLink × ℝ → X) (he : IsOpenEmbedding e) :
    TwoSidedCollar (fun a => e (a, 0)) := ⟨e, he, fun _ => rfl⟩

/-- The controlled bands cover the complement of a compact set. Each point also
lies in a relatively compact level cap. Compactness of either collar side suffices. -/
theorem exists_cover_and_level_caps_of_compact_side (i₀ : T)
    (e : T → RoundLink × ℝ → X) (he : ∀ i, IsOpenEmbedding (e i))
    (hbounded : ∀ i, ¬ IsConnected (levelNeckCollar (e i) (he i)).complement →
      IsCompact (closure (levelNeckCollar (e i) (he i)).negativeSide) ∨
        IsCompact (closure (levelNeckCollar (e i) (he i)).positiveSide))
    (b : T → ℝ) (hb : ∀ i, 0 < b i) (z : T → X) (r : T → ℝ)
    (hr : Continuous r) (hp : ∀ i, 0 < r i)
    (hsmall : ∀ i, collarBand (e i) ⊆ ball (z i) (r i))
    (hbig : ∀ i, ball (z i) (6 * r i) ⊆ openCollarBand (e i) (b i))
    (ho : ∀ i, ∀ᶠ j in 𝓝 i, (ball (z i) (r i) ∩ ball (z j) (r j)).Nonempty)
    (R f : X → ℝ) (hc : Continuous R) (hpos : ∀ x, 0 < R x) (hf : Continuous f)
    (hcurv : ∀ ε > 0, ∃ j, ∀ x ∈ collarBand (e j), R x < ε)
    (hlevel : ∀ i, ∃ a : ℝ, ∀ y, f (e i (y, 0)) = a) {C : ℝ}
    (hmarker : ∀ x, IsLocalExtr f x → R x = C)
    (hsc : ∀ i x, x ∈ openCollarBand (e i) (b i) → R x < C) :
    ∃ K : Set X, IsCompact K ∧ (Kᶜ ⊆ ⋃ i, openCollarBand (e i) (b i)) ∧
      ∀ x : X, ∃ U : Set X, IsOpen U ∧ IsCompact (closure U) ∧ x ∈ U ∧
        ∃ a : ℝ, ∀ y ∈ frontier U, f y = a := by
  let : PathConnectedSpace X := .of_locallyPathConnectedSpace
  let mid (i : T) := fun y => e i (y, 0)
  let c (i : T) : TwoSidedCollar (mid i) := levelNeckCollar (e i) (he i)
  have hlong (i : T) : ball (z i) (6 * r i) ⊆ range (e i) :=
    (hbig i).trans (image_subset_range _ _)
  have hmid (i : T) : range (mid i) ⊆ collarBand (e i) := by
    rintro x ⟨y, rfl⟩
    exact ⟨(y,0), ⟨mem_univ _, by norm_num, by norm_num⟩, rfl⟩
  have hN (i : T) : ∃ N : NeckSides X, N.middle = range (mid i) ∧
      N.band = openCollarBand (e i) (b i) ∧ frontier N.cap = range (mid i) ∧ N.cap.Nonempty := by
    obtain ⟨U, V, hU, hV, hnU, hnV, hd, hu, _, _⟩ :=
      exists_spherical_collar_sides e he z r hr hp hsmall hlong ho hc hpos hcurv i
    have hs : ¬ IsConnected (c i).complement := by
      intro h
      have hcover : (c i).complement = U ∪ V := hu.symm
      rcases h.isPreconnected.subset_or_subset hU hV hd hcover.subset with h | h
      · obtain ⟨x, hx⟩ := hnV.nonempty
        exact disjoint_left.mp hd (h (hcover.symm.subset (Or.inr hx))) hx
      · obtain ⟨x, hx⟩ := hnU.nonempty
        exact disjoint_left.mp hd hx (h (hcover.symm.subset (Or.inl hx)))
    exact exists_neckSides_of_compact_side (c i) hs (hb i) (hbounded i hs)
  choose N hS hB hfront hne using hN
  let E := {x | R x = C}
  have hmark (i : T) : ((N i).cap ∩ E).Nonempty := by
    obtain ⟨a, ha⟩ := hlevel i
    have hbdy : ∀ x ∈ frontier (N i).cap, f x = a := by
      rw [hfront]
      rintro _ ⟨y, rfl⟩
      exact ha y
    obtain ⟨x, hx, hm⟩ := exists_localExtr_of_eqOn_frontier (N i).isOpen_cap (hne i)
      (N i).compact_cap hf hbdy
    exact ⟨x, hx, hmarker _ hm⟩
  have havoids (i : T) : Disjoint E (N i).band := by
    rw [hB]
    exact disjoint_left.mpr fun x hx hb => (hsc i x hb).ne hx
  have hloc (i : T) : ∀ᶠ j in 𝓝 i, (N j).middle ⊆ (N i).band := by
    filter_upwards [eventually_ball_subset_six_of_overlap z r hr hp ho i] with j hj
    rw [hS, hB]
    exact (((hmid j).trans (hsmall j)).trans hj.2).trans (hbig i)
  have hesc (K : Set X) (hK : IsCompact K) : ∃ j, Disjoint K (N j).middle := by
    obtain ⟨j, hj⟩ := exists_disjoint_collarBand_of_curvature hc hpos hcurv K hK
    exact ⟨j, (hS j) ▸ hj.mono_right (hmid j)⟩
  obtain ⟨p, _, hall, hcov⟩ :=
    exists_common_cap_point_and_compl_subset_iUnion N E hmark havoids hloc hesc i₀
  refine ⟨closure (N i₀).cap, (N i₀).compact_cap, ?_, fun x => ?_⟩
  · simpa only [hB] using (compl_subset_compl.mpr subset_closure).trans hcov
  · obtain ⟨j, hj⟩ := exists_cap_containing_of_common_point N p hall hesc x
    obtain ⟨a, ha⟩ := hlevel j
    refine ⟨_, (N j).isOpen_cap, (N j).compact_cap, hj, a, ?_⟩
    rw [hfront]
    rintro _ ⟨y, rfl⟩
    exact ha y

/-- The controlled open bands cover the complement of a compact set. No continuous
family of parametrizations, centers, separating sections or cap markers is assumed. -/
theorem exists_compact_compl_subset_iUnion_level_necks (i₀ : T)
    (hends : ¬ HasAtLeastEnds X 2)
    (e : T → RoundLink × ℝ → X) (he : ∀ i, IsOpenEmbedding (e i))
    (b : T → ℝ) (hb : ∀ i, 0 < b i) (z : T → X) (r : T → ℝ)
    (hr : Continuous r) (hp : ∀ i, 0 < r i)
    (hsmall : ∀ i, collarBand (e i) ⊆ ball (z i) (r i))
    (hbig : ∀ i, ball (z i) (6 * r i) ⊆ openCollarBand (e i) (b i))
    (ho : ∀ i, ∀ᶠ j in 𝓝 i, (ball (z i) (r i) ∩ ball (z j) (r j)).Nonempty)
    (R f : X → ℝ) (hc : Continuous R) (hpos : ∀ x, 0 < R x) (hf : Continuous f)
    (hcurv : ∀ ε > 0, ∃ j, ∀ x ∈ collarBand (e j), R x < ε)
    (hlevel : ∀ i, ∃ a : ℝ, ∀ y, f (e i (y, 0)) = a) {C : ℝ}
    (hmarker : ∀ x, IsLocalExtr f x → R x = C)
    (hsc : ∀ i x, x ∈ openCollarBand (e i) (b i) → R x < C) :
    ∃ K : Set X, IsCompact K ∧ Kᶜ ⊆ ⋃ i, openCollarBand (e i) (b i) := by
  have hbounded (i : T) (hs : ¬ IsConnected (levelNeckCollar (e i) (he i)).complement) :
      IsCompact (closure (levelNeckCollar (e i) (he i)).negativeSide) ∨
        IsCompact (closure (levelNeckCollar (e i) (he i)).positiveSide) := by
    let c := levelNeckCollar (e i) (he i)
    have hcompact : IsCompact (range (fun a => e i (a, 0))) :=
      isCompact_range ((he i).continuous.comp (continuous_id.prodMk continuous_const))
    exact (exactly_one_compact_closure_of_not_hasAtLeastEnds_two hends hcompact
      c.isConnected_negativeSide c.isConnected_positiveSide c.isOpen_negativeSide
      c.isOpen_positiveSide
      (c.disjoint_negativeSide_positiveSide_of_disconnected hs)
      c.complement_eq_negativeSide_union_positiveSide.symm).imp And.left And.left
  obtain ⟨K, hK, hcov, _⟩ := exists_cover_and_level_caps_of_compact_side i₀ e he
    hbounded b hb z r hr hp hsmall hbig ho R f hc hpos hf hcurv hlevel hmarker hsc
  exact ⟨K, hK, hcov⟩

end BryantBlueprint.SphericalEnd
