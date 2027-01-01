/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.ConnectedSum.DoubleDegree
public import Smoothability.ConnectedSum.Intersection
public import Smoothability.Topology.IntersectionRealSignature

/-! # The actual intersection pairing and signature of a double -/

public section
noncomputable section

open Topology ContinuousMap DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.ChartConnectedSum

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]
  (f : C(Model4, M)) (hf : IsOpenEmbedding f)

/-- The two blocks of the double are the original pairing with opposite
orientations. Both are obtained from actual geometric collapse maps. -/
theorem exists_double_intersectionForm_split
    (u : integralSingularHomology 4 (ChartConnectedSum f hf f hf))
    (hu : IsFundamentalClass4 u) :
    ∃ v : integralSingularHomology 4 M, IsFundamentalClass4 v ∧
      ∀ a b : IntegralH2 (ChartConnectedSum f hf f hf),
        intersectionForm u a b =
          intersectionForm v (integralH2Equiv f hf f hf a).1 (integralH2Equiv f hf f hf b).1 +
          intersectionForm (-v) (integralH2Equiv f hf f hf a).2
            (integralH2Equiv f hf f hf b).2 := by
  obtain ⟨P, hl, hr, hfix, hfiber⟩ := exists_pinchLeft f hf f hf
  let Q := P.comp (swapMap f hf f hf)
  have hQl : Q.comp (left f hf f hf) = P.comp (right f hf f hf) := by
    ext x
    exact congrArg P (swapMap_left f hf f hf x)
  have hQr : Q.comp (right f hf f hf) = P.comp (left f hf f hf) := by
    ext x
    exact congrArg P (swapMap_right f hf f hf x)
  have hQu : integralSingularHomologyMap 4 Q u = -integralSingularHomologyMap 4 P u := by
    rw [show Q = P.comp (swapMap f hf f hf) from rfl, integralSingularHomologyMap_comp,
      LinearMap.comp_apply, integralHomologyMap_doubleSwap, map_neg]
  refine ⟨integralSingularHomologyMap 4 P u,
    isFundamentalClass4_map_pinchLeft f hf f hf P hfix hfiber u hu, ?_⟩
  intro a b
  have h := intersectionForm_split f hf f hf u
    (integralH2Equiv f hf f hf a).1 (integralH2Equiv f hf f hf b).1
    (integralH2Equiv f hf f hf a).2 (integralH2Equiv f hf f hf b).2
  simp only [Prod.mk.eta, LinearEquiv.symm_apply_apply] at h
  rw [intersectionForm_pinchLeft f hf f hf P hl hr,
    intersectionForm_pinchRight f hf f hf Q (hQl ▸ hr) (hQr ▸ hl), hQu] at h
  exact h

/-- The double has an actual integral isometry to a pairing and its negative. -/
theorem exists_double_intersectionForm_isometry
    (u : integralSingularHomology 4 (ChartConnectedSum f hf f hf))
    (hu : IsFundamentalClass4 u) :
    ∃ v : integralSingularHomology 4 M, IsFundamentalClass4 v ∧
      Nonempty (@LinearMap.BilinForm.IsometryEquiv ℤ
        (IntegralH2 (ChartConnectedSum f hf f hf)) (IntegralH2 M × IntegralH2 M)
        _ _ _ _ Prod.instModule (intersectionForm u)
        (LinearMap.BilinForm.prod (intersectionForm v) (intersectionForm (-v)))) := by
  obtain ⟨v, hv, h⟩ := exists_double_intersectionForm_split f hf u hu
  let e := (integralH2Equiv f hf f hf).toAddEquiv.toIntLinearEquiv
    (modM := inferInstance) (modM₂ := Prod.instModule)
  let : Module ℤ (IntegralH2 M × IntegralH2 M) := Prod.instModule
  refine ⟨v, hv, ⟨{ toLinearEquiv := e, map_app' := ?_ }⟩⟩
  intro a b
  rw [LinearMap.BilinForm.prod_apply]
  exact (h a b).symm

/-- A prescribed input orientation determines a corresponding orientation of
the double whose two blocks are exactly the prescribed pairing and its negative. -/
theorem exists_double_intersectionForm_isometry_with_orientation
    (v : integralSingularHomology 4 M) (hv : IsFundamentalClass4 v) :
    ∃ u : integralSingularHomology 4 (ChartConnectedSum f hf f hf), IsFundamentalClass4 u ∧
      Nonempty (@LinearMap.BilinForm.IsometryEquiv ℤ
        (IntegralH2 (ChartConnectedSum f hf f hf)) (IntegralH2 M × IntegralH2 M)
        _ _ _ _ Prod.instModule (intersectionForm u)
        (LinearMap.BilinForm.prod (intersectionForm v) (intersectionForm (-v)))) := by
  obtain ⟨u, hu⟩ := exists_fundamentalClass f hf f hf
  obtain ⟨w, hw, ⟨e⟩⟩ := exists_double_intersectionForm_isometry f hf u hu
  let : Module ℤ (IntegralH2 M × IntegralH2 M) := Prod.instModule
  rcases fundamentalClass4_eq_or_eq_neg v w hv hw with rfl | rfl
  · exact ⟨u, hu, ⟨e⟩⟩
  · refine ⟨-u, isFundamentalClass4_neg u hu,
      ⟨{ toLinearEquiv := e.toLinearEquiv, map_app' := ?_ }⟩⟩
    intro a b
    change (LinearMap.BilinForm.prod (intersectionForm v) (intersectionForm (-v)))
      (e a) (e b) = intersectionForm (-u) a b
    have he := e.map_app b a
    simp only [intersectionForm_neg, LinearMap.neg_apply, LinearMap.BilinForm.prod_apply]
      at he ⊢
    omega

/-- Every orientation of the double has signature zero. -/
theorem intersectionSignature_double
    (u : integralSingularHomology 4 (ChartConnectedSum f hf f hf))
    (hu : IsFundamentalClass4 u) : intersectionSignature u hu = 0 := by
  have h := intersectionSignature_homeomorph (swapHomeomorph f hf f hf) u hu
  change intersectionSignature (integralSingularHomologyMap 4 (swapMap f hf f hf) u) _ =
    intersectionSignature u hu at h
  simp only [integralHomologyMap_doubleSwap, intersectionSignature_neg u hu] at h
  omega

end Smoothability.ChartConnectedSum
