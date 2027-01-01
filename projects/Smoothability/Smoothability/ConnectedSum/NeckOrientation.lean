/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.ConnectedSum.PieceOrientation
public import Smoothability.ConnectedSum.InversionLocalDegree

/-! # The actual local orientation comparison across the inversion neck -/

public section
noncomputable section

open Set Topology DifferentialGeometry.Topology IndexTheory.Donaldson
open Smoothability.TopOrientation

namespace Smoothability.ChartConnectedSum

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  (f : C(Model4, M)) (hf : IsOpenEmbedding f) (g : C(Model4, N)) (hg : IsOpenEmbedding g)

/-- The original left coordinate embedding of the punctured model into the sum. -/
@[expose] def neckLeft : C(↥({0}ᶜ : Set Model4), ChartConnectedSum f hf g hg) :=
  (left f hf g hg).comp (puncturedChartMap f hf.injective)

/-- The original right coordinate embedding of the punctured model into the sum. -/
@[expose] def neckRight : C(↥({0}ᶜ : Set Model4), ChartConnectedSum f hf g hg) :=
  (right f hf g hg).comp (puncturedChartMap g hg.injective)

theorem isOpenEmbedding_neckLeft : IsOpenEmbedding (neckLeft f hf g hg) :=
  (isOpenEmbedding_left f hf g hg).comp (isOpenEmbedding_puncturedChartMap f hf)

theorem isOpenEmbedding_neckRight : IsOpenEmbedding (neckRight f hf g hg) :=
  (isOpenEmbedding_right f hf g hg).comp (isOpenEmbedding_puncturedChartMap g hg)

/-- The two actual neck parametrizations differ by radial inversion. -/
theorem neckLeft_eq_neckRight_comp_inversion :
    neckLeft f hf g hg = (neckRight f hf g hg).comp
      (ContinuousMap.ofClass (puncturedInversionHomeomorph (E := Model4))) := by
  ext x
  exact left_chart_eq_right_inversion f hf g hg x

variable [T2Space M] [T2Space N]

/-- The original punctured-model inclusion carries the left neck pullback to
the local orientation of the collapse-induced input class in its full chart. -/
theorem localHomologyMap_neckLeft_pullback
    [CompactSpace M] [ChartedSpace Model4 M] [SimplyConnectedSpace M]
    (P : C(ChartConnectedSum f hf g hg, M))
    (hfix : ∀ x : ↥({f 0}ᶜ : Set M),
      (x : M) ∉ f '' Metric.ball (0 : Model4) 2 → P (left f hf g hg x) = x)
    (hfiber : ∀ x : ↥({f 0}ᶜ : Set M), (x : M) ∉ range f →
      ∀ z, P z = x → z = left f hf g hg x)
    (u : integralSingularHomology 4 (ChartConnectedSum f hf g hg))
    (hu : IsFundamentalClass4 u) (v : ↥({0}ᶜ : Set Model4)) :
    integralRelativeHomologyMap 4 (ContinuousMap.subtypeVal ({0}ᶜ : Set Model4))
      (show MapsTo (ContinuousMap.subtypeVal ({0}ᶜ : Set Model4))
        ({v}ᶜ : Set ↥({0}ᶜ : Set Model4)) ({(v : Model4)}ᶜ : Set Model4) from
          fun _ hx h => hx (Subtype.ext h))
      (localHomologyPullback 4 (neckLeft f hf g hg) (isOpenEmbedding_neckLeft f hf g hg) u v) =
      localHomologyPullback 4 f hf (integralSingularHomologyMap 4 P u) (v : Model4) := by
  let i : C(↥({0}ᶜ : Set Model4), Model4) := ContinuousMap.subtypeVal _
  have hi : IsOpenEmbedding i := isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal
  let k := puncturedChartMap f hf.injective
  have hk : IsOpenEmbedding k := isOpenEmbedding_puncturedChartMap f hf
  let j : C(↥({f 0}ᶜ : Set M), M) := ContinuousMap.subtypeVal _
  have hj : IsOpenEmbedding j := isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal
  have hpoint := congrFun (localHomologyPullback_pinchLeft f hf g hg P hfix hfiber u hu) (k v)
  have heq : localHomologyPullback 4 (neckLeft f hf g hg)
      (isOpenEmbedding_neckLeft f hf g hg) u v =
      localHomologyPullback 4 (f.comp i) (hf.comp hi) (integralSingularHomologyMap 4 P u) v := by
    apply (integralLocalHomologyMap_bijective_of_openEmbedding 4 k hk v).injective
    change integralRelativeHomologyMap 4 k _
        (localHomologyPullback 4 ((left f hf g hg).comp k) _ u v) =
      integralRelativeHomologyMap 4 k _
        (localHomologyPullback 4 (j.comp k) _ (integralSingularHomologyMap 4 P u) v)
    rw [localHomologyMap_pullback_comp 4 k hk (left f hf g hg)
      (isOpenEmbedding_left f hf g hg), localHomologyMap_pullback_comp 4 k hk j hj]
    exact hpoint
  rw [heq]
  exact localHomologyMap_pullback_comp 4 i hi f hf _ v

/-- The original punctured-model inclusion carries the right neck pullback to
the local orientation of the collapse-induced input class in its full chart. -/
theorem localHomologyMap_neckRight_pullback
    [CompactSpace N] [ChartedSpace Model4 N] [SimplyConnectedSpace N]
    (P : C(ChartConnectedSum f hf g hg, N))
    (hfix : ∀ x : ↥({g 0}ᶜ : Set N),
      (x : N) ∉ g '' Metric.ball (0 : Model4) 2 → P (right f hf g hg x) = x)
    (hfiber : ∀ x : ↥({g 0}ᶜ : Set N), (x : N) ∉ range g →
      ∀ z, P z = x → z = right f hf g hg x)
    (u : integralSingularHomology 4 (ChartConnectedSum f hf g hg))
    (hu : IsFundamentalClass4 u) (v : ↥({0}ᶜ : Set Model4)) :
    integralRelativeHomologyMap 4 (ContinuousMap.subtypeVal ({0}ᶜ : Set Model4))
      (show MapsTo (ContinuousMap.subtypeVal ({0}ᶜ : Set Model4))
        ({v}ᶜ : Set ↥({0}ᶜ : Set Model4)) ({(v : Model4)}ᶜ : Set Model4) from
          fun _ hx h => hx (Subtype.ext h))
      (localHomologyPullback 4 (neckRight f hf g hg) (isOpenEmbedding_neckRight f hf g hg) u v) =
      localHomologyPullback 4 g hg (integralSingularHomologyMap 4 P u) (v : Model4) := by
  let i : C(↥({0}ᶜ : Set Model4), Model4) := ContinuousMap.subtypeVal _
  have hi : IsOpenEmbedding i := isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal
  let k := puncturedChartMap g hg.injective
  have hk : IsOpenEmbedding k := isOpenEmbedding_puncturedChartMap g hg
  let j : C(↥({g 0}ᶜ : Set N), N) := ContinuousMap.subtypeVal _
  have hj : IsOpenEmbedding j := isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal
  have hpoint := congrFun (localHomologyPullback_pinchRight f hf g hg P hfix hfiber u hu) (k v)
  have heq : localHomologyPullback 4 (neckRight f hf g hg)
      (isOpenEmbedding_neckRight f hf g hg) u v =
      localHomologyPullback 4 (g.comp i) (hg.comp hi) (integralSingularHomologyMap 4 P u) v := by
    apply (integralLocalHomologyMap_bijective_of_openEmbedding 4 k hk v).injective
    change integralRelativeHomologyMap 4 k _
        (localHomologyPullback 4 ((right f hf g hg).comp k) _ u v) =
      integralRelativeHomologyMap 4 k _
        (localHomologyPullback 4 (j.comp k) _ (integralSingularHomologyMap 4 P u) v)
    rw [localHomologyMap_pullback_comp 4 k hk (right f hf g hg)
      (isOpenEmbedding_right f hf g hg), localHomologyMap_pullback_comp 4 k hk j hj]
    exact hpoint
  rw [heq]
  exact localHomologyMap_pullback_comp 4 i hi g hg _ v

/-- At a unit coordinate vector, the two neck charts pull any actual degree-four
class back to opposite local classes. This is the local orientation sign used
when matching the two independently prescribed input fundamental classes. -/
theorem localHomologyPullback_neckRight_eq_neg
    (u : integralSingularHomology 4 (ChartConnectedSum f hf g hg))
    (v : ↥({0}ᶜ : Set Model4)) (hv : ‖(v : Model4)‖ = 1) :
    localHomologyPullback 4 (neckRight f hf g hg) (isOpenEmbedding_neckRight f hf g hg) u v =
      -localHomologyPullback 4 (neckLeft f hf g hg) (isOpenEmbedding_neckLeft f hf g hg) u v := by
  have h := localHomologyMap_pullback_comp_at 4
    (ContinuousMap.ofClass (puncturedInversionHomeomorph (E := Model4)))
    puncturedInversionHomeomorph.isOpenEmbedding
    (neckRight f hf g hg) (isOpenEmbedding_neckRight f hf g hg) u v v
    (puncturedInversion_fixed_of_norm_eq_one v hv)
  rw [integralLocalHomologyMap_puncturedInversion v hv] at h
  simpa only [← neckLeft_eq_neckRight_comp_inversion] using h.symm

/-- In the original full coordinate charts, the two collapse-induced local
orientations are opposite at a unit neck point. -/
theorem localHomologyPullback_pinches_eq_neg
    [CompactSpace M] [CompactSpace N] [ChartedSpace Model4 M] [ChartedSpace Model4 N]
    [SimplyConnectedSpace M] [SimplyConnectedSpace N]
    (P : C(ChartConnectedSum f hf g hg, M))
    (hPfix : ∀ x : ↥({f 0}ᶜ : Set M),
      (x : M) ∉ f '' Metric.ball (0 : Model4) 2 → P (left f hf g hg x) = x)
    (hPfiber : ∀ x : ↥({f 0}ᶜ : Set M), (x : M) ∉ range f →
      ∀ z, P z = x → z = left f hf g hg x)
    (Q : C(ChartConnectedSum f hf g hg, N))
    (hQfix : ∀ x : ↥({g 0}ᶜ : Set N),
      (x : N) ∉ g '' Metric.ball (0 : Model4) 2 → Q (right f hf g hg x) = x)
    (hQfiber : ∀ x : ↥({g 0}ᶜ : Set N), (x : N) ∉ range g →
      ∀ z, Q z = x → z = right f hf g hg x)
    (u : integralSingularHomology 4 (ChartConnectedSum f hf g hg))
    (hu : IsFundamentalClass4 u) (v : ↥({0}ᶜ : Set Model4)) (hv : ‖(v : Model4)‖ = 1) :
    localHomologyPullback 4 g hg (integralSingularHomologyMap 4 Q u) (v : Model4) =
      -localHomologyPullback 4 f hf (integralSingularHomologyMap 4 P u) (v : Model4) := by
  rw [← localHomologyMap_neckRight_pullback f hf g hg Q hQfix hQfiber u hu v,
    localHomologyPullback_neckRight_eq_neg f hf g hg u v hv, map_neg,
    localHomologyMap_neckLeft_pullback f hf g hg P hPfix hPfiber u hu v]

end Smoothability.ChartConnectedSum
