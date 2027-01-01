/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.ConnectedSum.CollapseCohomology
public import Smoothability.ConnectedSum.CollapseFundamentalClass
public import TauCeti.LinearAlgebra.BilinearForm.Prod
public import Smoothability.Topology.OrientationIndependence

/-! # The integral intersection form of the actual chosen connected sum -/

public section
noncomputable section

open Topology DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.ChartConnectedSum

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
  [ChartedSpace Model4 M] [ChartedSpace Model4 N]
  [SimplyConnectedSpace M] [SimplyConnectedSpace N]
  (f : C(Model4, M)) (hf : IsOpenEmbedding f) (g : C(Model4, N)) (hg : IsOpenEmbedding g)

/-- For every actual fundamental class of the chosen sum, the two collapse maps
induce actual fundamental classes of the inputs and the natural H² decomposition
identifies the intersection pairing with their orthogonal sum. -/
theorem exists_intersectionForm_split
    (u : integralSingularHomology 4 (ChartConnectedSum f hf g hg))
    (hu : IsFundamentalClass4 u) :
    ∃ (uM : integralSingularHomology 4 M) (uN : integralSingularHomology 4 N),
      IsFundamentalClass4 uM ∧ IsFundamentalClass4 uN ∧
      ∀ a b : IntegralH2 (ChartConnectedSum f hf g hg),
        intersectionForm u a b =
          intersectionForm uM (integralH2Equiv f hf g hg a).1 (integralH2Equiv f hf g hg b).1 +
          intersectionForm uN (integralH2Equiv f hf g hg a).2 (integralH2Equiv f hf g hg b).2 := by
  obtain ⟨P, hPl, hPr, hPfix, hPfiber⟩ := exists_pinchLeft f hf g hg
  obtain ⟨Q, hQl, hQr, hQfix, hQfiber⟩ := exists_pinchRight f hf g hg
  refine ⟨integralSingularHomologyMap 4 P u, integralSingularHomologyMap 4 Q u,
    isFundamentalClass4_map_pinchLeft f hf g hg P hPfix hPfiber u hu,
    isFundamentalClass4_map_pinchRight f hf g hg Q hQfix hQfiber u hu, ?_⟩
  intro a b
  have h := intersectionForm_split f hf g hg u
    (integralH2Equiv f hf g hg a).1 (integralH2Equiv f hf g hg b).1
    (integralH2Equiv f hf g hg a).2 (integralH2Equiv f hf g hg b).2
  simp only [Prod.mk.eta, LinearEquiv.symm_apply_apply] at h
  rw [intersectionForm_pinchLeft f hf g hg P hPl hPr,
    intersectionForm_pinchRight f hf g hg Q hQl hQr] at h
  exact h

/-- The preceding identity is an actual integral isometry on singular H².
The input orientations here are induced by the two geometric collapse maps. -/
theorem exists_intersectionForm_isometry
    (u : integralSingularHomology 4 (ChartConnectedSum f hf g hg))
    (hu : IsFundamentalClass4 u) :
    ∃ (uM : integralSingularHomology 4 M) (uN : integralSingularHomology 4 N),
      IsFundamentalClass4 uM ∧ IsFundamentalClass4 uN ∧
      Nonempty (@LinearMap.BilinForm.IsometryEquiv ℤ
        (IntegralH2 (ChartConnectedSum f hf g hg)) (IntegralH2 M × IntegralH2 N)
        _ _ _ _ Prod.instModule (intersectionForm u)
        (LinearMap.BilinForm.prod (intersectionForm uM) (intersectionForm uN))) := by
  obtain ⟨uM, uN, hM, hN, h⟩ := exists_intersectionForm_split f hf g hg u hu
  let e := (integralH2Equiv f hf g hg).toAddEquiv.toIntLinearEquiv
    (modM := inferInstance) (modM₂ := Prod.instModule)
  let : Module ℤ (IntegralH2 M × IntegralH2 N) := Prod.instModule
  refine ⟨uM, uN, hM, hN, ⟨{
    toLinearEquiv := e
    map_app' := ?_ }⟩⟩
  intro a b
  rw [LinearMap.BilinForm.prod_apply]
  exact (h a b).symm

/-- A prescribed orientation on the left input can always be matched by choosing
the orientation of the sum. The right input receives its induced orientation. -/
theorem exists_intersectionForm_isometry_with_left
    (uM : integralSingularHomology 4 M) (hM : IsFundamentalClass4 uM) :
    ∃ (u : integralSingularHomology 4 (ChartConnectedSum f hf g hg))
      (uN : integralSingularHomology 4 N),
      IsFundamentalClass4 u ∧ IsFundamentalClass4 uN ∧
      Nonempty (@LinearMap.BilinForm.IsometryEquiv ℤ
        (IntegralH2 (ChartConnectedSum f hf g hg)) (IntegralH2 M × IntegralH2 N)
        _ _ _ _ Prod.instModule (intersectionForm u)
        (LinearMap.BilinForm.prod (intersectionForm uM) (intersectionForm uN))) := by
  obtain ⟨u, hu⟩ := exists_fundamentalClass f hf g hg
  obtain ⟨vM, vN, hvM, hvN, ⟨e⟩⟩ := exists_intersectionForm_isometry f hf g hg u hu
  let : Module ℤ (IntegralH2 M × IntegralH2 N) := Prod.instModule
  rcases fundamentalClass4_eq_or_eq_neg uM vM hM hvM with rfl | rfl
  · exact ⟨u, vN, hu, hvN, ⟨e⟩⟩
  · refine ⟨-u, -vN, isFundamentalClass4_neg u hu, isFundamentalClass4_neg vN hvN,
      ⟨{ toLinearEquiv := e.toLinearEquiv, map_app' := ?_ }⟩⟩
    intro a b
    change (LinearMap.BilinForm.prod (intersectionForm uM) (intersectionForm (-vN)))
      (e a) (e b) = intersectionForm (-u) a b
    have he := e.map_app b a
    simp only [intersectionForm_neg, LinearMap.neg_apply, LinearMap.BilinForm.prod_apply]
      at he ⊢
    omega

end Smoothability.ChartConnectedSum
