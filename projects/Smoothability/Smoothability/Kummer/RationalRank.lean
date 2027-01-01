/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.HomologySplitting
public import Smoothability.Kummer.TorusNegationHomology

/-! # Rank twenty-two of the actual Kummer surface's rational second homology -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology

namespace Smoothability.Kummer

/-- The actual homology transfer of the original free quotient projection. -/
@[expose] def freeQuotientHomologyTransfer (k : Type) [CommRing k] (n : ℕ) :
    singularModuleHomology k n FreeTorusQuotient ⟶ singularModuleHomology k n FreeTorus :=
  singularHomologyTransfer (p := TopCat.ofHom freeQuotientProjection)
    isQuotientCoveringMap_freeQuotientProjection.isCoveringMap
    isQuotientCoveringMap_freeQuotientProjection.finite_fiber n

/-- In degree two the deck-sum formula is twice the identity on the original punctured torus. -/
theorem freeQuotient_projection_comp_homologyTransfer_two (k : Type) [Field k] :
    ModuleCat.ofHom (singularModuleHomologyMap k 2 freeQuotientProjection) ≫
      freeQuotientHomologyTransfer k 2 = 2 • 𝟙 _ := by
  have h := singularHomologyMap_comp_transfer (k := k)
    (p := TopCat.ofHom freeQuotientProjection)
    isQuotientCoveringMap_freeQuotientProjection 2
  have h₁ : (TopCat.ofHom ⟨fun x : FreeTorus => (1 : ℤˣ) • x,
      isQuotientCoveringMap_freeQuotientProjection.continuous_const_smul (1 : ℤˣ)⟩) =
      𝟙 (TopCat.of FreeTorus) := by ext x : 1; exact one_smul ℤˣ x
  have hn : ((singularHomologyFunctor.{0} (ModuleCat.{0} k) 2).obj (ModuleCat.of k k)).map
      (TopCat.ofHom freeTorusSignInvolution) = 𝟙 _ :=
    ModuleCat.hom_ext (freeTorusSignInvolution_homologyTwo k)
  simp only [UnitsInt.univ, Finset.sum_insert (by decide : (1 : ℤˣ) ∉ {(-1 : ℤˣ)}),
    Finset.sum_singleton, h₁, CategoryTheory.Functor.map_id] at h
  change _ = 𝟙 _ + ((singularHomologyFunctor.{0} (ModuleCat.{0} k) 2).obj
    (ModuleCat.of k k)).map (TopCat.ofHom freeTorusSignInvolution) at h
  rw [hn, ← two_smul ℕ] at h
  exact h

/-- The original quotient projection is injective on rational second homology. -/
theorem freeQuotient_rationalHomologyTwo_projection_injective :
    Function.Injective (singularModuleHomologyMap ℚ 2 freeQuotientProjection) := by
  intro a b hab
  have ha := ConcreteCategory.congr_hom
    (freeQuotient_projection_comp_homologyTransfer_two ℚ) a
  have hb := ConcreteCategory.congr_hom
    (freeQuotient_projection_comp_homologyTransfer_two ℚ) b
  change freeQuotientHomologyTransfer ℚ 2
    (singularModuleHomologyMap ℚ 2 freeQuotientProjection a) = 2 • a at ha
  change freeQuotientHomologyTransfer ℚ 2
    (singularModuleHomologyMap ℚ 2 freeQuotientProjection b) = 2 • b at hb
  have h : (2 : ℕ) • a = 2 • b := ha.symm.trans
    ((congrArg (freeQuotientHomologyTransfer ℚ 2) hab).trans hb)
  have hQ : (2 : ℚ) • a = (2 : ℚ) • b := by
    simpa only [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat] using h
  have hc := congrArg (fun c => (1 / 2 : ℚ) • c) hQ
  simpa only [smul_smul, one_div_mul_cancel (by norm_num : (2 : ℚ) ≠ 0), one_smul] using hc

/-- This isomorphism is induced by the actual degree-two covering projection. -/
@[expose] def freeQuotientRationalHomologyTwoEquiv :
    singularModuleHomology ℚ 2 FreeTorus ≃ₗ[ℚ] singularModuleHomology ℚ 2 FreeTorusQuotient :=
  LinearEquiv.ofBijective (singularModuleHomologyMap ℚ 2 freeQuotientProjection)
    ⟨freeQuotient_rationalHomologyTwo_projection_injective,
      freeQuotient_rationalHomology_projection_surjective 2⟩

/-- The regular quotient contributes exactly six rational dimensions. -/
theorem freeQuotient_rationalHomologyTwo_finrank :
    Module.finrank ℚ (singularModuleHomology ℚ 2 FreeTorusQuotient) = 6 := by
  rw [← freeQuotientRationalHomologyTwoEquiv.finrank_eq, freeTorus_homologyTwo_finrank]

/-- The actual smooth simply connected Kummer carrier has rational second Betti number twenty-two.
Integral torsion-freeness and the integral-rank comparison remain separate statements. -/
theorem surface_rationalHomologyTwo_finrank_twentyTwo :
    Module.finrank ℚ (singularModuleHomology ℚ 2 Surface) = 22 := by
  rw [surface_rationalHomologyTwo_finrank, freeQuotient_rationalHomologyTwo_finrank]

end Smoothability.Kummer
