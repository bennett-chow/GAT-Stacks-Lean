/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleCupEvaluation
public import Smoothability.Topology.CohomologyProduct
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-! # Actual coefficient change from integral singular cochains

The map extends the integer value on each original simplex to the target ring.
No interchange of tensor product with an infinite cochain product is used.
-/

public section
noncomputable section

open CategoryTheory AlgebraicTopology
open scoped Simplicial

namespace Smoothability

local instance integerCastSourceLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.instLinear

variable (k : Type) [CommRing k] (X : Type) [TopologicalSpace X]

/-- Ordinary cochains as actual module morphisms on singular chains. -/
abbrev singularModuleCochain (n : ℕ) :=
  ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)).X n ⟶ ModuleCat.of k k

/-- Integer coefficient change preserves every simplex value, followed by the ring map. -/
@[expose] def singularCochainIntegerCast (n : ℕ) :
    singularModuleCochain ℤ X n →+ singularModuleCochain k X n where
  toFun φ := (TauCeti.cochainValuesEquiv k (ModuleCat.of k k)
    (TopCat.toSSet.obj (TopCat.of X)) n).symm
      (fun σ => Int.castRingHom k
        (TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ ℤ) (TopCat.toSSet.obj (TopCat.of X)) n φ σ))
  map_zero' := by
    apply (TauCeti.cochainValuesEquiv k (ModuleCat.of k k)
      (TopCat.toSSet.obj (TopCat.of X)) n).injective
    rw [LinearEquiv.apply_symm_apply, map_zero]
    funext σ
    simp only [map_zero, Pi.zero_apply]
  map_add' φ ψ := by
    apply (TauCeti.cochainValuesEquiv k (ModuleCat.of k k)
      (TopCat.toSSet.obj (TopCat.of X)) n).injective
    simp only [map_add, LinearEquiv.apply_symm_apply]
    funext σ
    simp only [map_add, Pi.add_apply]

/-- Simplex values are changed by the original coefficient ring homomorphism. -/
theorem singularCochainIntegerCast_values (n : ℕ) (φ : singularModuleCochain ℤ X n)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    TauCeti.cochainValuesEquiv k (ModuleCat.of k k) (TopCat.toSSet.obj (TopCat.of X)) n
      (singularCochainIntegerCast k X n φ) σ =
        Int.castRingHom k
          (TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ ℤ)
            (TopCat.toSSet.obj (TopCat.of X)) n φ σ) := by
  exact congrFun ((TauCeti.cochainValuesEquiv k (ModuleCat.of k k)
    (TopCat.toSSet.obj (TopCat.of X)) n).apply_symm_apply _) σ

/-- Restricting scalars of the actual target cochain complex retains its original cochains. -/
@[expose] def singularCochainsOverIntegers : CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  ((ModuleCat.restrictScalars (Int.castRingHom k)).mapHomologicalComplex (.up ℕ)).obj
    ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k))

/-- Coefficient change commutes with the actual alternating-face differential. -/
theorem singularCochainIntegerCast_d (n : ℕ) (φ : singularModuleCochain ℤ X n) :
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)).d (n + 1) n ≫
      singularCochainIntegerCast k X n φ =
    singularCochainIntegerCast k X (n + 1)
      (((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).d (n + 1) n ≫ φ) := by
  apply (TauCeti.cochainValuesEquiv k (ModuleCat.of k k)
    (TopCat.toSSet.obj (TopCat.of X)) (n + 1)).injective
  funext σ
  simp only [TauCeti.cochainValuesEquiv_d, singularCochainIntegerCast_values,
    map_sum, map_zsmul]

/-- The actual cochain map from integers, viewed as a morphism of integral complexes. -/
@[expose] def singularCochainIntegerCastMap :
    (TopCat.of X).singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) ⟶
      singularCochainsOverIntegers k X where
  f n := ModuleCat.ofHom
    (X := ((TopCat.of X).singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).X n)
    (Y := (singularCochainsOverIntegers k X).X n)
    (intLinearMapOfAdd
      (mA := ModuleCat.isModule (((TopCat.of X).singularCochainComplex
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).X n))
      (mB := ModuleCat.isModule ((singularCochainsOverIntegers k X).X n))
      (singularCochainIntegerCast k X n))
  comm' i j hij := by
    have hij : i + 1 = j := hij
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    change ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)).d (i + 1) i ≫
      singularCochainIntegerCast k X i φ =
        singularCochainIntegerCast k X (i + 1)
          (((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).d (i + 1) i ≫ φ)
    exact singularCochainIntegerCast_d k X i φ

end Smoothability
