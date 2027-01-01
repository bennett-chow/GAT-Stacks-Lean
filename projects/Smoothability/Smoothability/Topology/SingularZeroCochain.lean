/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

/-! # Actual singular zero-cochains from functions on points -/

public section
noncomputable section
open CategoryTheory Limits Preadditive
open scoped Simplicial

universe u

namespace Smoothability
variable {R A : Type u} [CommRing R] [AddCommGroup A] [Module R A]
  (X : TopCat.{u})

/-- Extend a function on points linearly over the original singular zero-chains. -/
@[expose] def singularZeroCochain (f : X → A) :
    ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X 0 ⟶ ModuleCat.of R A :=
  Cofan.IsColimit.desc ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of R R) 0)
    fun x => ModuleCat.ofHom (LinearMap.toSpanSingleton R A (f (TopCat.toSSetObj₀Equiv x)))

/-- Evaluation on the original singular vertex recovers the specified coefficient. -/
@[reassoc]
theorem ι_singularZeroCochain (f : X → A) (x : (TopCat.toSSet.obj X) _⦋0⦌) :
    (TopCat.toSSet.obj X).ιChainComplex x ≫ singularZeroCochain (R := R) X f =
      ModuleCat.ofHom (LinearMap.toSpanSingleton R A (f (TopCat.toSSetObj₀Equiv x))) :=
  Cofan.IsColimit.fac _ _ x

/-- The vertex extension is additive in the actual pointwise function. -/
theorem singularZeroCochain_add (f g : X → A) :
    singularZeroCochain (R := R) X (f + g) = singularZeroCochain X f + singularZeroCochain X g := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [comp_add, ι_singularZeroCochain, ι_singularZeroCochain, ι_singularZeroCochain]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  exact smul_add r _ _

/-- The vertex extension respects scalar multiplication of the coefficient function. -/
theorem singularZeroCochain_smul (r : R) (f : X → A) :
    singularZeroCochain (R := R) X (r • f) = r • singularZeroCochain X f := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [Linear.comp_smul, ι_singularZeroCochain, ι_singularZeroCochain]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact smul_comm s r _

/-- Point functions map linearly into the original singular zero-cochains. -/
@[expose] def singularZeroCochainLinear :
    (X → A) →ₗ[R] (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X 0 ⟶
      ModuleCat.of R A) where
  toFun := singularZeroCochain X
  map_add' := singularZeroCochain_add X
  map_smul' := singularZeroCochain_smul X

/-- Extending point functions commutes with the singular chain map of an actual continuous map. -/
theorem singularZeroCochain_natural {Y : TopCat.{u}} (φ : X ⟶ Y) (f : Y → A) :
    (SSet.chainComplexMap (TopCat.toSSet.map φ) (ModuleCat.of R R)).f 0 ≫
      singularZeroCochain Y f = singularZeroCochain X (f ∘ φ) := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [SSet.ι_chainComplexMap_f_assoc, ι_singularZeroCochain, ι_singularZeroCochain]
  rfl

/-- A point function constant on the endpoints of every singular edge is an actual zero-cocycle. -/
theorem singularZeroCochain_boundary (f : X → A)
    (hf : ∀ s : (TopCat.toSSet.obj X) _⦋1⦌,
      f (TauCeti.TopCat.target₁ s) = f (TauCeti.TopCat.source₁ s)) :
    ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).d 1 0 ≫
      singularZeroCochain X f = 0 := by
  apply SSet.chainComplex_hom_ext
  intro s
  rw [SSet.ιChainComplex_d_assoc (n := 0), comp_zero]
  rw [show (∑ i : Fin (0 + 2), (-1 : ℤ) ^ i.val •
      (TopCat.toSSet.obj X).ιChainComplex ((TopCat.toSSet.obj X).δ i s)) =
        (TopCat.toSSet.obj X).ιChainComplex ((TopCat.toSSet.obj X).δ 0 s) -
          (TopCat.toSSet.obj X).ιChainComplex ((TopCat.toSSet.obj X).δ 1 s) by
    simp [Fin.sum_univ_two, sub_eq_add_neg]]
  rw [sub_comp, ι_singularZeroCochain, ι_singularZeroCochain,
    TauCeti.TopCat.toSSetObj₀Equiv_δ_zero, TauCeti.TopCat.toSSetObj₀Equiv_δ_one, hf s,
    sub_self]

end Smoothability
