/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import IndexTheory.Donaldson.IntersectionForm
public import IndexTheory.Donaldson.BoundaryEvaluation
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeHomeomorphism
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv

/-!
# Naturality of the actual intersection form

The maps below are the original singular (co)homology maps. In particular, a
homeomorphism transports a fundamental class by the actual map on H₄, and its
pullback gives an integral isometry of the corresponding intersection pairings.
No smooth atlas or finite-generation premise is used.
-/

public section

noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pullback on actual integral singular cohomology is an equivalence for a homeomorphism. -/
def integralCohomologyHomeomorphEquiv (n : ℕ) (e : X ≃ₜ Y) :
    integralSingularCohomology n Y ≃ₗ[ℤ] integralSingularCohomology n X where
  __ := integralSingularCohomologyMap n ⟨e, e.continuous⟩
  invFun := integralSingularCohomologyMap n ⟨e.symm, e.symm.continuous⟩
  left_inv := by
    intro a
    have h : (⟨e, e.continuous⟩ : C(X, Y)).comp ⟨e.symm, e.symm.continuous⟩ =
        ContinuousMap.id Y := by ext y; exact e.apply_symm_apply y
    have hc := integralSingularCohomologyMap_comp n
      (⟨e.symm, e.symm.continuous⟩ : C(Y, X)) ⟨e, e.continuous⟩
    rw [h, integralSingularCohomologyMap_id] at hc
    exact (LinearMap.congr_fun hc a).symm
  right_inv := by
    intro a
    have h : (⟨e.symm, e.symm.continuous⟩ : C(Y, X)).comp ⟨e, e.continuous⟩ =
        ContinuousMap.id X := by ext x; exact e.symm_apply_apply x
    have hc := integralSingularCohomologyMap_comp n
      (⟨e, e.continuous⟩ : C(X, Y)) ⟨e.symm, e.symm.continuous⟩
    rw [h, integralSingularCohomologyMap_id] at hc
    exact (LinearMap.congr_fun hc a).symm

@[simp]
theorem integralCohomologyHomeomorphEquiv_apply (n : ℕ) (e : X ≃ₜ Y)
    (a : integralSingularCohomology n Y) :
    integralCohomologyHomeomorphEquiv n e a =
      integralSingularCohomologyMap n ⟨e, e.continuous⟩ a := by rfl

/-- The cap-defined pairing obeys the usual pullback/pushforward identity. -/
theorem intersectionForm_natural (f : C(X, Y)) (u : integralSingularHomology 4 X)
    (a b : IntegralH2 Y) :
    intersectionForm u (integralSingularCohomologyMap 2 f a)
        (integralSingularCohomologyMap 2 f b) =
      intersectionForm (integralSingularHomologyMap 4 f u) a b := by
  change capEvaluation 2 (integralSingularCohomologyMap 2 f b)
    (integralSingularCohomologyCapProduct 2 2 (integralSingularCohomologyMap 2 f a) u) = _
  rw [capEvaluation_natural, integralSingularCohomologyCapProduct_natural]
  rfl

/-- Local-generator fundamental classes push forward under the actual map on H₄. -/
theorem isFundamentalClass4_map_homeomorph (e : X ≃ₜ Y)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u) :
    IsFundamentalClass4 (integralSingularHomologyMap 4 ⟨e, e.continuous⟩ u) := by
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  let he : Set.MapsTo e ({x}ᶜ : Set X) ({e x}ᶜ : Set Y) := fun _ hx => e.injective.ne hx
  let E := (integralLocalHomologyHomeomorphIso 4 e x).toLinearEquiv
  have hE : E.toLinearMap = integralRelativeHomologyMap 4 ⟨e, e.continuous⟩ he := by rfl
  have hn := LinearMap.congr_fun (integralAbsoluteToRelative_natural 4
    (⟨e, e.continuous⟩ : C(X, Y)) he) u
  have hfun : (fun z : ℤ => z • integralAbsoluteToRelative 4 ({e x}ᶜ : Set Y)
      (integralSingularHomologyMap 4 ⟨e, e.continuous⟩ u)) =
      E ∘ (fun z : ℤ => z • integralAbsoluteToRelative 4 ({x}ᶜ : Set X) u) := by
    funext z
    simp only [Function.comp_apply]
    rw [← LinearEquiv.coe_toLinearMap, hE]
    rw [map_zsmul]
    exact congrArg (fun a => z • a) hn
  rw [hfun]
  exact E.bijective.comp (hu x)

/-- Fundamentalness is invariant under the actual homeomorphism map on H₄. -/
theorem isFundamentalClass4_map_homeomorph_iff (e : X ≃ₜ Y)
    (u : integralSingularHomology 4 X) :
    IsFundamentalClass4 (integralSingularHomologyMap 4 ⟨e, e.continuous⟩ u) ↔
      IsFundamentalClass4 u := by
  constructor
  · intro hu
    have h := isFundamentalClass4_map_homeomorph e.symm _ hu
    have he : (⟨e.symm, e.symm.continuous⟩ : C(Y, X)).comp ⟨e, e.continuous⟩ =
        ContinuousMap.id X := by ext x; exact e.symm_apply_apply x
    have hc := integralSingularHomologyMap_comp 4
      (⟨e, e.continuous⟩ : C(X, Y)) ⟨e.symm, e.symm.continuous⟩
    rw [he, integralSingularHomologyMap_id] at hc
    have hcu := LinearMap.congr_fun hc u
    simpa only [show integralSingularHomologyMap 4 ⟨e.symm, e.symm.continuous⟩
      (integralSingularHomologyMap 4 ⟨e, e.continuous⟩ u) = u from hcu.symm] using h
  · exact isFundamentalClass4_map_homeomorph e u

/-- The original cohomology pullback is an isometry for the pushed-forward orientation. -/
def intersectionFormHomeomorphIsometry (e : X ≃ₜ Y) (u : integralSingularHomology 4 X) :
    LinearMap.BilinForm.IsometryEquiv
      (intersectionForm (integralSingularHomologyMap 4 ⟨e, e.continuous⟩ u))
      (intersectionForm u) where
  __ := integralCohomologyHomeomorphEquiv 2 e
  map_app' := fun a b => intersectionForm_natural ⟨e, e.continuous⟩ u a b

@[simp]
theorem intersectionFormHomeomorphIsometry_apply (e : X ≃ₜ Y)
    (u : integralSingularHomology 4 X) (a : IntegralH2 Y) :
    intersectionFormHomeomorphIsometry e u a =
      integralSingularCohomologyMap 2 ⟨e, e.continuous⟩ a := by rfl

/-- The rank of actual H² is invariant under a homeomorphism. -/
theorem integralH2_finrank_homeomorph (e : X ≃ₜ Y) :
    Module.finrank ℤ (IntegralH2 X) = Module.finrank ℤ (IntegralH2 Y) :=
  (integralCohomologyHomeomorphEquiv 2 e).finrank_eq.symm

end Smoothability
