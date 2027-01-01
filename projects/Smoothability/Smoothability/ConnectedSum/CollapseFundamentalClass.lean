/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.ConnectedSum.Collapse
public import Smoothability.Topology.LocalDegree

/-! # Collapse maps preserve actual local-generator fundamental classes -/

public section
noncomputable section

open Set Topology Metric ContinuousMap DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

/-- A noncompact space cannot fill a compact space by an embedding. -/
theorem exists_notMem_range_of_embedding
    {E M : Type*} [TopologicalSpace E] [NoncompactSpace E]
    [TopologicalSpace M] [CompactSpace M] (f : E → M) (hf : IsEmbedding f) :
    ∃ x, x ∉ range f := by
  by_contra! h
  have hr : range f = univ := eq_univ_of_forall h
  apply noncompact_univ E
  apply hf.isCompact_iff.mpr
  rw [image_univ, hr]
  exact isCompact_univ

namespace ChartConnectedSum

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]
  (f : C(Model4, M)) (hf : IsOpenEmbedding f) (g : C(Model4, N)) (hg : IsOpenEmbedding g)

/-- The actual collapse preserves fundamentalness because it is the identity on
an open neighborhood of a point with a unique preimage. -/
theorem isFundamentalClass4_map_pinchLeft
    (P : C(ChartConnectedSum f hf g hg, M))
    (hfix : ∀ x : ↥({f 0}ᶜ : Set M),
      (x : M) ∉ f '' ball (0 : Model4) 2 → P (left f hf g hg x) = x)
    (hfiber : ∀ x : ↥({f 0}ᶜ : Set M), (x : M) ∉ range f →
      ∀ z, P z = x → z = left f hf g hg x)
    (u : integralSingularHomology 4 (ChartConnectedSum f hf g hg))
    (hu : IsFundamentalClass4 u) :
    IsFundamentalClass4 (integralSingularHomologyMap 4 P u) := by
  obtain ⟨m, hm⟩ := exists_notMem_range_of_embedding f hf.isEmbedding
  let U : Set M := (f '' closedBall (0 : Model4) 2)ᶜ
  have hU : IsOpen U :=
    ((isCompact_closedBall (0 : Model4) 2).image f.continuous).isClosed.isOpen_compl
  have hUP : U ⊆ ({f 0}ᶜ : Set M) := by
    intro x hx he
    exact hx ⟨0, mem_closedBall_self (by norm_num), he.symm⟩
  let k : C(U, ↥({f 0}ᶜ : Set M)) := ContinuousMap.inclusion hUP
  have hk : IsOpenEmbedding k :=
    IsOpenEmbedding.inclusion hUP (hU.preimage continuous_subtype_val)
  let i : C(U, ChartConnectedSum f hf g hg) := (left f hf g hg).comp k
  let j : C(U, M) := ContinuousMap.subtypeVal U
  have hi : IsOpenEmbedding i := (isOpenEmbedding_left f hf g hg).comp hk
  have hj : IsOpenEmbedding j := hU.isOpenEmbedding_subtypeVal
  have hij : P.comp i = j := by
    ext x
    exact hfix (k x) (fun h => x.property (image_mono ball_subset_closedBall h))
  have hmU : m ∈ U := fun h => hm (image_subset_range _ _ h)
  let x : U := ⟨m, hmU⟩
  have hsingle : ∀ z, P z = j x → z = i x := hfiber (k x) hm
  have hgen := local_generator_map_of_open_section 4 P i hi j hj hij x hsingle u (hu (i x))
  exact isFundamentalClass4_of_local_generator_at _ (j x) hgen

omit [CompactSpace M] [ChartedSpace Model4 M] [SimplyConnectedSpace M] in
/-- The second collapse preserves fundamentalness by the same local degree argument. -/
theorem isFundamentalClass4_map_pinchRight
    [CompactSpace N] [ChartedSpace Model4 N] [SimplyConnectedSpace N]
    (P : C(ChartConnectedSum f hf g hg, N))
    (hfix : ∀ x : ↥({g 0}ᶜ : Set N),
      (x : N) ∉ g '' ball (0 : Model4) 2 → P (right f hf g hg x) = x)
    (hfiber : ∀ x : ↥({g 0}ᶜ : Set N), (x : N) ∉ range g →
      ∀ z, P z = x → z = right f hf g hg x)
    (u : integralSingularHomology 4 (ChartConnectedSum f hf g hg))
    (hu : IsFundamentalClass4 u) :
    IsFundamentalClass4 (integralSingularHomologyMap 4 P u) := by
  let Q : C(ChartConnectedSum g hg f hf, N) := P.comp (swapMap g hg f hf)
  have hQfix (x : ↥({g 0}ᶜ : Set N)) (hx : (x : N) ∉ g '' ball (0 : Model4) 2) :
      Q (left g hg f hf x) = x := by
    change P (swapMap g hg f hf (left g hg f hf x)) = x
    rw [swapMap_left]
    exact hfix x hx
  have hQfiber (x : ↥({g 0}ᶜ : Set N)) (hx : (x : N) ∉ range g)
      (z : ChartConnectedSum g hg f hf) (hz : Q z = x) : z = left g hg f hf x := by
    apply (swapHomeomorph g hg f hf).injective
    change swapMap g hg f hf z = swapMap g hg f hf (left g hg f hf x)
    rw [swapMap_left]
    exact hfiber x hx (swapMap g hg f hf z) hz
  have hu' := isFundamentalClass4_map_homeomorph (swapHomeomorph f hf g hg) u hu
  have hres := isFundamentalClass4_map_pinchLeft g hg f hf Q hQfix hQfiber _ hu'
  have hcomp : Q.comp (swapMap f hf g hg) = P := by
    ext x
    change P (swapMap g hg f hf (swapMap f hf g hg x)) = P x
    rw [swapMap_swapMap]
  have hmap := LinearMap.congr_fun (integralSingularHomologyMap_comp 4
    (swapMap f hf g hg) Q) u
  rw [hcomp] at hmap
  exact hmap.symm ▸ hres

end ChartConnectedSum
end Smoothability
