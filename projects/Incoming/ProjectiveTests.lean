/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted audit. The localization identity is adapted from Peng Lu's
linear_fraction in NativeDiscMarkingPointlines (#2176).
-/
import ProjectiveQuotient
import Mathlib.Tactic.Ring

/-! # Read a normalized coordinate at the original homogeneous prime -/

noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra ratioAlgebra

variable {n : ℕ} {M : Scheme.{0}}

private lemma linear_fraction (i b : Fin (n + 1)) (c : ℂ)
    (hp : X i - C c * X b ∈ grading n 1) :
    Away.isLocalizationElem (𝒜 := grading n) (variable_degree b) hp =
      ratio b i - algebraMap ℂ (RatioRing b) c := by
  apply val_injective
  rw [val_sub]
  let B := (⟨(X b : MvPolynomial _ ℂ) ^ 1, 1, rfl⟩ : Submonoid.powers (X b))
  change Localization.mk ((X i - C c * X b) ^ 1) B =
    Localization.mk (X i ^ 1) B - Localization.mk (C c) 1
  rw [Localization.sub_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  use 1
  simp only [B, pow_one, mul_one, OneMemClass.coe_one, one_mul]
  ring

variable (j : M ⟶ Proj (grading n)) (b : Fin (n + 1)) (I : Ideal (RatioRing b))
  (k : Spec (CommRingCat.of (RatioRing b ⧸ I)) ⟶ M)
  (square : k ≫ j = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ standardOpen b)

include square in
/-- The full principal open cut out by X i − c X b pulls back to the
principal open of the given quotient coordinate minus that same scalar. -/
theorem chart_linear_open (i : Fin (n + 1)) (c : ℂ) :
    (k ≫ j) ⁻¹ᵁ Proj.basicOpen (grading n) (X i - C c * X b) =
      PrimeSpectrum.basicOpen
        (quotientRatio b I i - algebraMap ℂ (RatioRing b ⧸ I) c) := by
  have hp : X i - C c * X b ∈ grading n 1 :=
    (isHomogeneous_X ℂ i).sub ((isHomogeneous_X ℂ b).C_mul c)
  rw [square, Scheme.Hom.comp_preimage, standardOpen,
    Proj.awayι_preimage_basicOpen (𝒜 := grading n) (variable_degree b) Nat.one_pos hp Nat.one_pos,
    SpecMap_preimage_basicOpen]
  change PrimeSpectrum.basicOpen (Ideal.Quotient.mk I
      (Away.isLocalizationElem (𝒜 := grading n) (variable_degree b) hp)) =
    PrimeSpectrum.basicOpen (Ideal.Quotient.mk I (ratio b i) -
      Ideal.Quotient.mk I (algebraMap ℂ (RatioRing b) c))
  rw [linear_fraction i b c hp, map_sub]

include square in
/-- This test is at the closed point of the actual arrow a followed by k.
It holds on singular and smooth charts alike. -/
theorem chart_linear_test (a : Point (RatioRing b ⧸ I)) (i : Fin (n + 1)) (c : ℂ) :
    X i - C c * X b ∈ (j (k (a.val (IsLocalRing.closedPoint ℂ)))).asHomogeneousIdeal ↔
      pointAlgEquiv (RatioRing b ⧸ I) a (quotientRatio b I i) = c := by
  have h : a.val (IsLocalRing.closedPoint ℂ) ∈
        (k ≫ j) ⁻¹ᵁ Proj.basicOpen (grading n) (X i - C c * X b) ↔
      pointAlgEquiv (RatioRing b ⧸ I) a (quotientRatio b I i) ≠ c := by
    rw [chart_linear_open j b I k square]
    change a ∈ principalDomain
      (quotientRatio b I i - algebraMap ℂ (RatioRing b ⧸ I) c) ↔ _
    rw [mem_principalDomain_iff, map_sub, AlgHom.commutes]
    exact not_congr sub_eq_zero
  rw [Scheme.Hom.mem_preimage, Scheme.Hom.comp_apply, Proj.mem_basicOpen] at h
  exact not_iff_not.mp h

end MMPCheck.Projective
end
