/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.RegularCovering
public import Smoothability.Topology.CohomologyTransfer
public import Mathlib.Algebra.Module.Rat

/-! # The actual two-sheet transfer for the regular torus quotient -/

public section
noncomputable section

open CategoryTheory Set Topology

namespace Smoothability.Kummer

/-- The original free torus quotient projection as a continuous map. -/
@[expose] def freeQuotientProjection : C(FreeTorus, FreeTorusQuotient) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

theorem isQuotientCoveringMap_freeQuotientProjection :
    IsQuotientCoveringMap freeQuotientProjection ℤˣ :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- Every fibre of the original free quotient has exactly two points. -/
theorem freeQuotientProjection_degree (q : FreeTorusQuotient) :
    Nat.card (freeQuotientProjection ⁻¹' {q}) = 2 := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  change Nat.card (freeQuotientProjection ⁻¹' {freeQuotientProjection x}) = 2
  rw [Nat.card_congr
    (isQuotientCoveringMap_freeQuotientProjection.fiberEquivGroup ⟨x, rfl⟩)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_units_int]

/-- The nontrivial actual deck transformation, on the original punctured torus. -/
@[expose] def freeTorusSignInvolution : C(FreeTorus, FreeTorus) :=
  ⟨fun x => (-1 : ℤˣ) • x, continuous_const_smul _⟩

/-- Its underlying torus map is negation. -/
@[simp]
theorem freeTorusSignInvolution_val (x : FreeTorus) :
    (freeTorusSignInvolution x).1 = -x.1 := by
  change ((-1 : ℤˣ) : ℤ) • x.1 = -x.1
  simp

/-- The cohomology transfer of this actual two-sheet covering. -/
@[expose] def freeQuotientCohomologyTransfer (k : Type) [CommRing k] (n : ℕ) :
    (TopCat.of FreeTorus).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n ⟶
      (TopCat.of FreeTorusQuotient).singularCohomology
        (ModuleCat.of k k) k (ModuleCat.of k k) n :=
  singularCohomologyTransfer
    (p := TopCat.ofHom freeQuotientProjection)
    isQuotientCoveringMap_freeQuotientProjection.isCoveringMap
    isQuotientCoveringMap_freeQuotientProjection.finite_fiber n

/-- The covering-degree identity keeps the factor two on the actual cohomology. -/
theorem freeQuotient_pullback_comp_transfer (k : Type) [CommRing k] (n : ℕ) :
    TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
        (TopCat.ofHom freeQuotientProjection) n ≫ freeQuotientCohomologyTransfer k n =
      2 • 𝟙 _ :=
  singularCohomologyMap_comp_transfer _ _ freeQuotientProjection_degree n

/-- The other composite is identity plus the actual sign involution's pullback. -/
theorem freeQuotient_transfer_comp_pullback (k : Type) [CommRing k] (n : ℕ) :
    freeQuotientCohomologyTransfer k n ≫
        TopCat.singularCohomologyMap (TopCat.ofHom freeQuotientProjection) n =
      𝟙 _ + TopCat.singularCohomologyMap (TopCat.ofHom freeTorusSignInvolution) n := by
  have h := singularCohomologyTransfer_comp_map (k := k)
    (p := TopCat.ofHom freeQuotientProjection)
    isQuotientCoveringMap_freeQuotientProjection n
  have h₁ : (TopCat.ofHom ⟨fun x : FreeTorus => (1 : ℤˣ) • x,
      isQuotientCoveringMap_freeQuotientProjection.continuous_const_smul (1 : ℤˣ)⟩) =
      𝟙 (TopCat.of FreeTorus) := by ext x : 1; exact one_smul ℤˣ x
  simp only [UnitsInt.univ, Finset.sum_insert (by decide : (1 : ℤˣ) ∉ {(-1 : ℤˣ)}),
    Finset.sum_singleton, h₁, TopCat.singularCohomologyMap_id] at h
  convert h using 1 <;> rfl

/-- Rational cohomology pulls back injectively along the original free quotient. -/
theorem freeQuotient_rationalCohomology_pullback_injective (n : ℕ) :
    Function.Injective (TopCat.singularCohomologyMap
      (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
      (TopCat.ofHom freeQuotientProjection) n).hom := by
  intro a b hab
  have ha := ConcreteCategory.congr_hom (freeQuotient_pullback_comp_transfer ℚ n) a
  have hb := ConcreteCategory.congr_hom (freeQuotient_pullback_comp_transfer ℚ n) b
  change freeQuotientCohomologyTransfer ℚ n
    (TopCat.singularCohomologyMap (TopCat.ofHom freeQuotientProjection) n a) = 2 • a at ha
  change freeQuotientCohomologyTransfer ℚ n
    (TopCat.singularCohomologyMap (TopCat.ofHom freeQuotientProjection) n b) = 2 • b at hb
  have h : (2 : ℕ) • a = 2 • b := ha.symm.trans
    ((congrArg (freeQuotientCohomologyTransfer ℚ n) hab).trans hb)
  have hQ : (2 : ℚ) • a = (2 : ℚ) • b := by
    simpa only [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat] using h
  have hc := congrArg (fun c => (1 / 2 : ℚ) • c) hQ
  simpa only [smul_smul, one_div_mul_cancel (by norm_num : (2 : ℚ) ≠ 0), one_smul] using hc

end Smoothability.Kummer
