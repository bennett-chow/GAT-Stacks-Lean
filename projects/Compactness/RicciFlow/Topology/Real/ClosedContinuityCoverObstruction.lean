/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Topology.Real.CompactExhaustionObstruction
/-! # Closed continuity sets cannot cover a region of dense discontinuities

If the discontinuity set of a function `D` is dense in a nonempty open subset `U` of a Baire
space, then countably many closed sets on each of which `D` is continuous cannot cover `U`, even
after removing a meagre exceptional set (in particular a countable set of reals). This sharpens
`Set.not_sdiff_subset_iUnion_compact_of_countable_dense` from compact sets avoiding a countable
dense set to arbitrary closed continuity sets.

It diagnoses the exhaustion step of the printed proof of Bamler's compactness Theorem 7.7: a
mean function with dense discontinuities would have no countable exhaustion of the time
interval by closed continuity sets, even after adding countably many bad times. It is not a
counterexample to that theorem.
-/
open Set Filter TopologicalSpace
open scoped Topology
namespace Set

/-- In a Baire space, if the discontinuities of `D` are dense in a nonempty open set `U`, then
no countable family of closed sets on each of which `D` is continuous covers `U` minus a meagre
set. -/
theorem not_sdiff_subset_iUnion_closed_of_dense_discontinuity {X Y : Type*}
    [TopologicalSpace X] [BaireSpace X] [TopologicalSpace Y] {D : X → Y} {U E : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) (hdisc : U ⊆ closure {x | ¬ ContinuousAt D x})
    (hE : IsMeagre E) {ι : Type*} [Countable ι] (J : ι → Set X)
    (hJ : ∀ k, IsClosed (J k)) (hDJ : ∀ k, ContinuousOn D (J k)) :
    ¬ U \ E ⊆ ⋃ k, J k := by
  intro hcover
  have hint (k : ι) : interior (J k) ∩ U = ∅ := by
    by_contra h
    obtain ⟨x, hxJ, hxU⟩ := nonempty_iff_ne_empty.mpr h
    obtain ⟨y, ⟨hyJ, -⟩, hyd⟩ :=
      mem_closure_iff.mp (hdisc hxU) _ (isOpen_interior.inter hU) ⟨hxJ, hxU⟩
    exact hyd ((hDJ k).continuousAt (mem_interior_iff_mem_nhds.mp hyJ))
  have hnd (k : ι) : IsNowhereDense (J k ∩ U) := by
    refine (isClosed_frontier.isNowhereDense_iff.mpr (interior_frontier (hJ k))).mono ?_
    rintro x ⟨hxJ, hxU⟩
    rw [(hJ k).frontier_eq]
    exact ⟨hxJ, fun hxi => (hint k).subset ⟨hxi, hxU⟩⟩
  apply not_isMeagre_of_isOpen hU hne
  refine (hE.union (isMeagre_iUnion fun k => (hnd k).isMeagre)).mono fun x hxU => ?_
  by_cases hxE : x ∈ E
  · exact Or.inl hxE
  · obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover ⟨hxU, hxE⟩)
    exact Or.inr (mem_iUnion.mpr ⟨k, hk, hxU⟩)

/-- In a Baire space, if the discontinuities of `D` are dense in a nonempty open set `U`, then
no countable family of closed sets on each of which `D` is continuous covers `U`. -/
theorem not_subset_iUnion_closed_of_dense_discontinuity {X Y : Type*}
    [TopologicalSpace X] [BaireSpace X] [TopologicalSpace Y] {D : X → Y} {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) (hdisc : U ⊆ closure {x | ¬ ContinuousAt D x})
    {ι : Type*} [Countable ι] (J : ι → Set X)
    (hJ : ∀ k, IsClosed (J k)) (hDJ : ∀ k, ContinuousOn D (J k)) :
    ¬ U ⊆ ⋃ k, J k := fun hcover =>
  not_sdiff_subset_iUnion_closed_of_dense_discontinuity hU hne hdisc
    (isNowhereDense_empty.isMeagre) J hJ hDJ (sdiff_subset.trans hcover)

end Set

namespace Real

/-- If the discontinuities of a function on the real line are dense in a nonempty open set `U`,
then countably many closed continuity sets cannot cover `U` minus a countable set. -/
theorem not_sdiff_subset_iUnion_closed_of_dense_discontinuity {Y : Type*}
    [TopologicalSpace Y] {D : ℝ → Y} {U Q : Set ℝ}
    (hU : IsOpen U) (hne : U.Nonempty) (hdisc : U ⊆ closure {x | ¬ ContinuousAt D x})
    (hQ : Q.Countable) {ι : Type*} [Countable ι] (J : ι → Set ℝ)
    (hJ : ∀ k, IsClosed (J k)) (hDJ : ∀ k, ContinuousOn D (J k)) :
    ¬ U \ Q ⊆ ⋃ k, J k :=
  Set.not_sdiff_subset_iUnion_closed_of_dense_discontinuity hU hne hdisc hQ.isMeagre_real J hJ hDJ

end Real
