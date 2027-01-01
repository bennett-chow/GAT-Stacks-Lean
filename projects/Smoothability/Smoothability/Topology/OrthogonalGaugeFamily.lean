/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TopologicalFamilyGerm
public import Smoothability.Topology.OrthogonalGaugeProduct
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! # Original SO(4) gauges as actual topological families and germs

This reuses the accepted original gauge product homeomorphism. The group map
retains its actual linear action, inverse and parameter pullback. It asserts
neither PL regularity of a varying gauge nor a classifying-space comparison.
-/

public section
noncomputable section

open TauCeti Set Filter Topology

namespace Smoothability

local notation "V" => Fin 4 → ℝ
local notation "SO" => TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)

variable (P : Type*) [TopologicalSpace P]

/-- Continuous original SO(4) gauges act as genuine topological product families.
Both continuity directions come from the accepted original gauge homeomorphism. -/
@[expose] def specialOrthogonalFourFamilyHom : C(P, SO) →* TopologicalHomeomorphismFamily P V where
  toFun b := ⟨specialOrthogonalFourGaugeProductHomeomorph b, ⟨fun _ => rfl, fun x => by
    change (x, (b x : V ≃ₗ[ℝ] V) 0) = (x, 0)
    rw [map_zero]⟩⟩
  map_one' := by
    apply TopologicalHomeomorphismFamily.ext
    intro z
    rfl
  map_mul' b c := by
    apply TopologicalHomeomorphismFamily.ext
    intro z
    rfl

/-- The original linear action is exactly the resulting family's fibre map. -/
theorem specialOrthogonalFourFamilyHom_apply (b : C(P, SO)) (z : P × V) :
    (specialOrthogonalFourFamilyHom P b).homeomorph z =
      (z.1, (b z.1 : V ≃ₗ[ℝ] V) z.2) := rfl

/-- The inverse family uses the original inverse SO(4) gauge. -/
theorem specialOrthogonalFourFamilyHom_inverse_apply (b : C(P, SO)) (z : P × V) :
    (specialOrthogonalFourFamilyHom P b).homeomorph.symm z =
      (z.1, ((b z.1)⁻¹ : V ≃ₗ[ℝ] V) z.2) := rfl

/-- The family construction retains all values of the original SO(4) gauge. -/
theorem specialOrthogonalFourFamilyHom_injective :
    Function.Injective (specialOrthogonalFourFamilyHom P) := by
  intro b c h
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  exact congrArg (fun e : TopologicalHomeomorphismFamily P V =>
    (e.homeomorph (x, v)).2) h

/-- The original SO(4) family map commutes with every continuous parameter pullback. -/
theorem specialOrthogonalFourFamilyHom_pullback {Q : Type*} [TopologicalSpace Q]
    (f : C(Q, P)) (b : C(P, SO)) :
    TopologicalHomeomorphismFamily.pullback f (specialOrthogonalFourFamilyHom P b) =
      specialOrthogonalFourFamilyHom Q (b.comp f) := by
  apply TopologicalHomeomorphismFamily.ext
  intro z
  rfl

/-- Actual continuous SO(4) gauges give automorphism germs of the original zero section. -/
@[expose] def specialOrthogonalFourGermHom : C(P, SO) →*
    SectionNeighborhoodGerm (productZeroSectionMap P V) (productProjectionMap P V)
      (productZeroSectionMap P V) (productProjectionMap P V) :=
  TopologicalHomeomorphismFamily.toGerm.comp (specialOrthogonalFourFamilyHom P)

/-- The gauge germ is represented by the accepted actual gauge product homeomorphism. -/
theorem specialOrthogonalFourGermHom_apply (b : C(P, SO)) :
    specialOrthogonalFourGermHom P b = SectionNeighborhoodGerm.mk
      (specialOrthogonalFourFamilyHom P b).toSectionNeighborhoodEquiv := rfl

/-- Passing an original SO(4) gauge to its germ loses no gauge information.
Agreement near zero forces equality of the linear fibre maps, by uniqueness
of their derivatives at zero. This does not assert injectivity for nonlinear families. -/
theorem specialOrthogonalFourGermHom_injective :
    Function.Injective (specialOrthogonalFourGermHom P) := by
  intro b c h
  change SectionNeighborhoodGerm.mk
      (specialOrthogonalFourFamilyHom P b).toSectionNeighborhoodEquiv =
    SectionNeighborhoodGerm.mk
      (specialOrthogonalFourFamilyHom P c).toSectionNeighborhoodEquiv at h
  obtain ⟨U, hsection, _, heq⟩ := (SectionNeighborhoodGerm.mk_eq_mk_iff _ _).mp h
  apply ContinuousMap.ext
  intro x
  let fb : V →L[ℝ] V := (b x : V ≃ₗ[ℝ] V).toContinuousLinearEquiv.toContinuousLinearMap
  let fc : V →L[ℝ] V := (c x : V ≃ₗ[ℝ] V).toContinuousLinearEquiv.toContinuousLinearMap
  have hu : {v : V | (x, v) ∈ U} ∈ 𝓝 (0 : V) :=
    (U.isOpen.preimage (continuous_const.prodMk continuous_id)).mem_nhds (hsection x)
  have hlocal : (fb : V → V) =ᶠ[𝓝 (0 : V)] (fc : V → V) := by
    filter_upwards [hu] with v hv
    exact congrArg Prod.snd (heq hv)
  have hd : fb = fc := by
    simpa only [ContinuousLinearMap.fderiv] using hlocal.fderiv_eq (𝕜 := ℝ)
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  exact congrArg (fun L : V →L[ℝ] V => L v) hd

end Smoothability
