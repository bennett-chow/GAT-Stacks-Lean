/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.AlgebraicGeometry.AffineScheme
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscInversePatch

/-! # Scheme restriction on a principal open -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {M X : Scheme.{u}}

/-- A principal open with full preimage inside an affine chart.
The localized chart algebra is a localization over the base. -/
def nativeDiscSchemeRestrictionContract (p : M ⟶ X) : Prop :=
  ∀ (U : X.Opens) (V : M.Opens) (e : V ≤ p ⁻¹ᵁ U) (d : Γ(X, U)),
    IsAffineOpen U → IsAffineOpen V → p ⁻¹ᵁ X.basicOpen d ≤ V →
    (letI := (p.appLE U V e).hom.toAlgebra
     ∀ (C : Type u) [CommRing C] [Algebra Γ(X, U) C] [Algebra Γ(M, V) C]
       [IsScalarTower Γ(X, U) Γ(M, V) C]
       [IsLocalization.Away (p.appLE U V e d) C], IsLocalization.Away d C) →
    IsIso (p ∣_ X.basicOpen d)

private lemma away_bijective {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (d : A) (S C : Type u) [CommRing S] [CommRing C]
    [Algebra A S] [Algebra B C] [IsLocalization.Away d S] [IsLocalization.Away (f d) C]
    (h : letI := f.toAlgebra
         ∀ (T : Type u) [CommRing T] [Algebra A T] [Algebra B T] [IsScalarTower A B T]
           [IsLocalization.Away (f d) T], IsLocalization.Away d T) :
    Function.Bijective (IsLocalization.Away.map S C f d) := by
  let : Algebra A B := f.toAlgebra
  let : Algebra A C := ((algebraMap B C).comp f).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' rfl
  have : IsLocalization.Away d C := h C
  apply IsLocalization.bijective (Submonoid.powers d)
  rw [IsLocalization.Away.map, IsLocalization.map_comp]
  rfl

private lemma restriction_iso (p : M ⟶ X) (U : X.Opens) (hU : IsAffineOpen U)
    (W : M.Opens) (hW : IsAffineOpen W) (hw : W = p ⁻¹ᵁ U)
    (h : IsIso (p.appLE U W hw.le)) : IsIso (p ∣_ U) := by
  subst W
  rw [p.appLE_eq_app] at h
  have he : (p ⁻¹ᵁ U).toSpecΓ ≫ Spec.map (p.app U) = (p ∣_ U) ≫ U.toSpecΓ :=
    Scheme.Opens.toSpecΓ_naturality p U
  rw [← hU.isoSpec_hom, ← hW.isoSpec_hom] at he
  rw [← isIso_comp_right_iff _ hU.isoSpec.hom, ← he]
  infer_instance

/-- The actual scheme restriction is invertible. Its domain is
the full preimage, with the section map on the original affine charts. -/
theorem native_disc_scheme_restriction (p : M ⟶ X) :
    nativeDiscSchemeRestrictionContract p := by
  intro U V e d hU hV hle h
  have he : M.basicOpen (p.appLE U V e d) = p ⁻¹ᵁ X.basicOpen d := by
    rw [Scheme.basicOpen_appLE, inf_eq_right.mpr hle]
  apply restriction_iso p _ (hU.basicOpen d) _ (hV.basicOpen _) he
  have := hU.isLocalization_basicOpen d
  have := hV.isLocalization_basicOpen (p.appLE U V e d)
  rw [IsAffineOpen.appLE_eq_away_map p hU hV e d, ConcreteCategory.isIso_iff_bijective]
  exact away_bijective (p.appLE U V e).hom d Γ(X, X.basicOpen d)
    Γ(M, M.basicOpen (p.appLE U V e d)) h

end DifferentialGeometry.PDE.RicciFlow
end
