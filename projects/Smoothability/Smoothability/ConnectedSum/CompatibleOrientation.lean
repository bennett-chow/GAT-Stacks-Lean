/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.ConnectedSum.NeckOrientation

/-! # Simultaneous collapse orientations for compatible chosen charts -/

public section
noncomputable section

open Set Topology DifferentialGeometry.Topology IndexTheory.Donaldson
open Smoothability.TopOrientation

namespace Smoothability.ChartConnectedSum

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
  [ChartedSpace Model4 M] [ChartedSpace Model4 N]
  [SimplyConnectedSpace M] [SimplyConnectedSpace N]
  (f : C(Model4, M)) (hf : IsOpenEmbedding f) (g : C(Model4, N)) (hg : IsOpenEmbedding g)

/-- When the two chosen coordinate orientations are opposite at a unit neck
point, an actual fundamental class of the sum pushes to both prescribed input
classes under the actual collapse maps. The chart compatibility premise is an
explicit local homology equation, to be supplied by oriented chart selection. -/
theorem exists_fundamentalClass_map_pinches_of_compatible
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
    (v : ↥({0}ᶜ : Set Model4)) (hv : ‖(v : Model4)‖ = 1)
    (uM : integralSingularHomology 4 M) (hM : IsFundamentalClass4 uM)
    (uN : integralSingularHomology 4 N)
    (hcompat : localHomologyPullback 4 g hg uN (v : Model4) =
      -localHomologyPullback 4 f hf uM (v : Model4)) :
    ∃ u : integralSingularHomology 4 (ChartConnectedSum f hf g hg),
      IsFundamentalClass4 u ∧ integralSingularHomologyMap 4 P u = uM ∧
        integralSingularHomologyMap 4 Q u = uN := by
  have hex : ∃ u : integralSingularHomology 4 (ChartConnectedSum f hf g hg),
      IsFundamentalClass4 u ∧ integralSingularHomologyMap 4 P u = uM := by
    obtain ⟨w, hw⟩ := exists_fundamentalClass f hf g hg
    have hPw := isFundamentalClass4_map_pinchLeft f hf g hg P hPfix hPfiber w hw
    rcases fundamentalClass4_eq_or_eq_neg uM (integralSingularHomologyMap 4 P w) hM hPw
      with h | h
    · exact ⟨w, hw, h⟩
    · exact ⟨-w, isFundamentalClass4_neg w hw, by rw [map_neg, h, neg_neg]⟩
  obtain ⟨u, hu, hPu⟩ := hex
  refine ⟨u, hu, hPu, ?_⟩
  have hlocal := localHomologyPullback_pinches_eq_neg f hf g hg
    P hPfix hPfiber Q hQfix hQfiber u hu v hv
  rw [hPu] at hlocal
  have heq := hlocal.trans hcompat.symm
  have hmap := congrArg (integralRelativeHomologyMap 4 g
    (show MapsTo g ({(v : Model4)}ᶜ : Set Model4) ({g v}ᶜ : Set N) from
      fun _ hx => hg.injective.ne hx)) heq
  rw [localHomologyMap_localHomologyPullback, localHomologyMap_localHomologyPullback] at hmap
  exact (integralAbsoluteToLocalFour_bijective (g v)).injective hmap

/-- Compatible coordinate orientations give the prescribed orthogonal sum on
actual integral singular cohomology. -/
theorem exists_intersectionForm_isometry_of_compatible
    (v : ↥({0}ᶜ : Set Model4)) (hv : ‖(v : Model4)‖ = 1)
    (uM : integralSingularHomology 4 M) (hM : IsFundamentalClass4 uM)
    (uN : integralSingularHomology 4 N)
    (hcompat : localHomologyPullback 4 g hg uN (v : Model4) =
      -localHomologyPullback 4 f hf uM (v : Model4)) :
    ∃ u : integralSingularHomology 4 (ChartConnectedSum f hf g hg),
      IsFundamentalClass4 u ∧
      Nonempty (@LinearMap.BilinForm.IsometryEquiv ℤ
        (IntegralH2 (ChartConnectedSum f hf g hg)) (IntegralH2 M × IntegralH2 N)
        _ _ _ _ Prod.instModule (intersectionForm u)
        (LinearMap.BilinForm.prod (intersectionForm uM) (intersectionForm uN))) := by
  obtain ⟨P, hPl, hPr, hPfix, hPfiber⟩ := exists_pinchLeft f hf g hg
  obtain ⟨Q, hQl, hQr, hQfix, hQfiber⟩ := exists_pinchRight f hf g hg
  obtain ⟨u, hu, hPu, hQu⟩ := exists_fundamentalClass_map_pinches_of_compatible
    f hf g hg P hPfix hPfiber Q hQfix hQfiber v hv uM hM uN hcompat
  have hform (a b : IntegralH2 (ChartConnectedSum f hf g hg)) :
      intersectionForm u a b =
        intersectionForm uM (integralH2Equiv f hf g hg a).1 (integralH2Equiv f hf g hg b).1 +
        intersectionForm uN (integralH2Equiv f hf g hg a).2 (integralH2Equiv f hf g hg b).2 := by
    have h := intersectionForm_split f hf g hg u
      (integralH2Equiv f hf g hg a).1 (integralH2Equiv f hf g hg b).1
      (integralH2Equiv f hf g hg a).2 (integralH2Equiv f hf g hg b).2
    simp only [Prod.mk.eta, LinearEquiv.symm_apply_apply] at h
    rw [intersectionForm_pinchLeft f hf g hg P hPl hPr,
      intersectionForm_pinchRight f hf g hg Q hQl hQr, hPu, hQu] at h
    exact h
  let e := (integralH2Equiv f hf g hg).toAddEquiv.toIntLinearEquiv
    (modM := inferInstance) (modM₂ := Prod.instModule)
  let : Module ℤ (IntegralH2 M × IntegralH2 N) := Prod.instModule
  refine ⟨u, hu, ⟨{ toLinearEquiv := e, map_app' := ?_ }⟩⟩
  intro a b
  rw [LinearMap.BilinForm.prod_apply]
  exact (hform a b).symm

end Smoothability.ChartConnectedSum
