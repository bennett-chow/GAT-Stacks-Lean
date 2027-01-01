/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.ConnectedSum.Intersection
public import Smoothability.Topology.OpenEmbeddingOrientation

/-! # The collapse-induced orientation agrees throughout each actual punctured piece -/

public section
noncomputable section

open Set Topology Metric DifferentialGeometry.Topology IndexTheory.Donaldson
open Smoothability.TopOrientation

namespace Smoothability.ChartConnectedSum

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
  [ChartedSpace Model4 M] [ChartedSpace Model4 N]
  [SimplyConnectedSpace M] [SimplyConnectedSpace N]
  (f : C(Model4, M)) (hf : IsOpenEmbedding f) (g : C(Model4, N)) (hg : IsOpenEmbedding g)

omit [CompactSpace N] [ChartedSpace Model4 N] [SimplyConnectedSpace N] in
/-- The fundamental class induced by a collapse agrees with the sum orientation
at every point of its original punctured piece, through the two actual open
embedding local-homology maps. Agreement outside the chart propagates by
connectedness and local representability. -/
theorem localHomologyPullback_pinchLeft
    (P : C(ChartConnectedSum f hf g hg, M))
    (hfix : ∀ x : ↥({f 0}ᶜ : Set M),
      (x : M) ∉ f '' ball (0 : Model4) 2 → P (left f hf g hg x) = x)
    (hfiber : ∀ x : ↥({f 0}ᶜ : Set M), (x : M) ∉ range f →
      ∀ z, P z = x → z = left f hf g hg x)
    (u : integralSingularHomology 4 (ChartConnectedSum f hf g hg))
    (hu : IsFundamentalClass4 u) :
    localHomologyPullback 4 (left f hf g hg) (isOpenEmbedding_left f hf g hg) u =
      localHomologyPullback 4 (ContinuousMap.subtypeVal ({f 0}ᶜ : Set M))
        isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal
        (integralSingularHomologyMap 4 P u) := by
  let : LocallyCompactSpace ↥({f 0}ᶜ : Set M) := ChartedSpace.locallyCompactSpace Model4 _
  let : PathConnectedSpace ↥({f 0}ᶜ : Set M) := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_of_finite (E := Model4) (by
      rw [← Module.finrank_eq_rank]
      norm_num [Model4]) (finite_singleton (f 0)))
  have huM := isFundamentalClass4_map_pinchLeft f hf g hg P hfix hfiber u hu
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
  have hlocal := localHomologyPullback_eq_of_open_section 4 P i hi j hj hij x hsingle u
  have hpoint := congrArg (integralRelativeHomologyMap 4 k
    (show MapsTo k ({x}ᶜ : Set U) ({k x}ᶜ : Set ↥({f 0}ᶜ : Set M)) from
      fun _ hx => hk.injective.ne hx)) hlocal
  change integralRelativeHomologyMap 4 k _
      (localHomologyPullback 4 ((left f hf g hg).comp k) hi u x) =
    integralRelativeHomologyMap 4 k _
      (localHomologyPullback 4
        ((ContinuousMap.subtypeVal ({f 0}ᶜ : Set M)).comp k) hj
          (integralSingularHomologyMap 4 P u) x) at hpoint
  rw [localHomologyMap_pullback_comp 4 k hk (left f hf g hg)
      (isOpenEmbedding_left f hf g hg),
    localHomologyMap_pullback_comp 4 k hk (ContinuousMap.subtypeVal ({f 0}ᶜ : Set M))
      isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal] at hpoint
  exact localGeneratorFamily_eq_of_eq_at
    (isLocallyRepresented_localHomologyPullback 4 _ _ u)
    (isLocallyRepresented_localHomologyPullback 4 _ _ (integralSingularHomologyMap 4 P u))
    (fun y => localHomologyPullback_generator 4 _ _ u y (hu _))
    (fun y => localHomologyPullback_generator 4 _ _ (integralSingularHomologyMap 4 P u) y (huM _))
    (k x) hpoint

omit [CompactSpace M] [ChartedSpace Model4 M] [SimplyConnectedSpace M] in
/-- The symmetric comparison holds throughout the second punctured piece. -/
theorem localHomologyPullback_pinchRight
    (P : C(ChartConnectedSum f hf g hg, N))
    (hfix : ∀ x : ↥({g 0}ᶜ : Set N),
      (x : N) ∉ g '' ball (0 : Model4) 2 → P (right f hf g hg x) = x)
    (hfiber : ∀ x : ↥({g 0}ᶜ : Set N), (x : N) ∉ range g →
      ∀ z, P z = x → z = right f hf g hg x)
    (u : integralSingularHomology 4 (ChartConnectedSum f hf g hg))
    (hu : IsFundamentalClass4 u) :
    localHomologyPullback 4 (right f hf g hg) (isOpenEmbedding_right f hf g hg) u =
      localHomologyPullback 4 (ContinuousMap.subtypeVal ({g 0}ᶜ : Set N))
        isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal
        (integralSingularHomologyMap 4 P u) := by
  let Q := P.comp (swapMap g hg f hf)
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
  let u' := integralSingularHomologyMap 4 (swapMap f hf g hg) u
  have hu' : IsFundamentalClass4 u' := isFundamentalClass4_map_homeomorph
    (swapHomeomorph f hf g hg) u hu
  have hL := localHomologyPullback_pinchLeft g hg f hf Q hQfix hQfiber u' hu'
  have hcomp : Q.comp (swapMap f hf g hg) = P := by
    ext x
    exact congrArg P (swapMap_swapMap f hf g hg x)
  have hmap : integralSingularHomologyMap 4 Q u' = integralSingularHomologyMap 4 P u := by
    change integralSingularHomologyMap 4 Q
      (integralSingularHomologyMap 4 (swapMap f hf g hg) u) = _
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp, hcomp]
  rw [hmap] at hL
  funext x
  have hij : (swapMap f hf g hg).comp (right f hf g hg) = left g hg f hf := by
    ext y
    exact swapMap_right f hf g hg y
  have hfib : ∀ z, swapMap f hf g hg z = left g hg f hf x → z = right f hf g hg x := by
    intro z hz
    apply (swapHomeomorph f hf g hg).injective
    exact hz.trans (swapMap_right f hf g hg x).symm
  exact (localHomologyPullback_eq_of_open_section 4 (swapMap f hf g hg)
    (right f hf g hg) (isOpenEmbedding_right f hf g hg)
    (left g hg f hf) (isOpenEmbedding_left g hg f hf) hij x hfib u).trans (congrFun hL x)

end Smoothability.ChartConnectedSum
