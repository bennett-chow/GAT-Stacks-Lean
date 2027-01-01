/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Singular.CrossProduct
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Kronecker evaluation of the original external products

The actual Alexander--Whitney external product pairs with the actual shuffle homology cross
product by pairing factor evaluations. Other bidegrees vanish. The proof descends tensor
cochain evaluation through actual cycles and uses the shuffle--Alexander--Whitney homotopy.
All chain and target coefficients are arbitrary modules over a commutative ring.
-/

public section
noncomputable section
open CategoryTheory Limits MonoidalCategory HomologicalComplex
namespace Smoothability
section Tensor
variable (k : Type) [CommRing k]
  (A B : ChainComplex (ModuleCat k) ℕ) (M N P : ModuleCat k)

/-- Evaluation of a tensor cup class on the matching homological tensor product is the
coefficient pairing applied to the two original Kronecker maps. -/
theorem kronecker_tensorCup (μ : M ⊗ N ⟶ P) (p q n : ℕ) (h : p + q = n)
    (a : (A.linearYonedaObj k M).homology p)
    (b : (B.linearYonedaObj k N).homology q) :
    homologyCross A B p q n h ≫
      TauCeti.ChainComplex.kronecker k (HomologicalComplex.tensorObj A B) P n
        (TauCeti.ChainComplex.cup k (𝟙 (HomologicalComplex.tensorObj A B)) μ p q n h a b) =
      (TauCeti.ChainComplex.kronecker k A M p a ⊗ₘ
        TauCeti.ChainComplex.kronecker k B N q b) ≫ μ := by
  obtain ⟨φ, rfl⟩ := moduleCat_homologyπ_surjective _ p a
  obtain ⟨ψ, rfl⟩ := moduleCat_homologyπ_surjective _ q b
  have : Epi (A.homologyπ p ⊗ₘ B.homologyπ q) :=
    (ModuleCat.epi_iff_surjective _).mpr
      (TensorProduct.map_surjective (moduleCat_homologyπ_surjective A p)
        (moduleCat_homologyπ_surjective B q))
  rw [← cancel_epi (A.homologyπ p ⊗ₘ B.homologyπ q)]
  rw [homologyπ_tensorHom_homologyCross_assoc, TauCeti.ChainComplex.cup_homologyπ,
    TauCeti.ChainComplex.kronecker_homologyπ,
    TauCeti.ChainComplex.iCycles_cupCycles]
  let af : A.X p ⟶ M := (A.linearYonedaObj k M).iCycles p φ
  let bf : B.X q ⟶ N := (B.linearYonedaObj k N).iCycles q ψ
  change cyclesCross A B p q n h ≫ (HomologicalComplex.tensorObj A B).iCycles n ≫
    TauCeti.ChainComplex.cupCochain k (𝟙 (HomologicalComplex.tensorObj A B)) μ p q n h af bf = _
  rw [TauCeti.ChainComplex.cupCochain_apply]
  simp only [HomologicalComplex.id_f, Category.id_comp]
  rw [cyclesCross_iCycles_assoc,
    TauCeti.ChainComplex.ιTensorObj_tensorCochain]
  rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    TauCeti.ChainComplex.kronecker_homologyπ, TauCeti.ChainComplex.kronecker_homologyπ]


/-- A tensor cup class vanishes on every homological tensor summand of another bidegree. -/
theorem kronecker_tensorCup_of_ne (μ : M ⊗ N ⟶ P)
    (p q i j n : ℕ) (h : p + q = n) (hij : i + j = n) (hip : i ≠ p)
    (a : (A.linearYonedaObj k M).homology p)
    (b : (B.linearYonedaObj k N).homology q) :
    homologyCross A B i j n hij ≫
      TauCeti.ChainComplex.kronecker k (HomologicalComplex.tensorObj A B) P n
        (TauCeti.ChainComplex.cup k (𝟙 (HomologicalComplex.tensorObj A B)) μ p q n h a b) = 0 := by
  obtain ⟨φ, rfl⟩ := moduleCat_homologyπ_surjective _ p a
  obtain ⟨ψ, rfl⟩ := moduleCat_homologyπ_surjective _ q b
  have : Epi (A.homologyπ i ⊗ₘ B.homologyπ j) :=
    (ModuleCat.epi_iff_surjective _).mpr
      (TensorProduct.map_surjective (moduleCat_homologyπ_surjective A i)
        (moduleCat_homologyπ_surjective B j))
  rw [← cancel_epi (A.homologyπ i ⊗ₘ B.homologyπ j)]
  rw [homologyπ_tensorHom_homologyCross_assoc, TauCeti.ChainComplex.cup_homologyπ,
    TauCeti.ChainComplex.kronecker_homologyπ, TauCeti.ChainComplex.iCycles_cupCycles]
  let af : A.X p ⟶ M := (A.linearYonedaObj k M).iCycles p φ
  let bf : B.X q ⟶ N := (B.linearYonedaObj k N).iCycles q ψ
  change cyclesCross A B i j n hij ≫ (HomologicalComplex.tensorObj A B).iCycles n ≫
    TauCeti.ChainComplex.cupCochain k (𝟙 (HomologicalComplex.tensorObj A B)) μ p q n h af bf = _
  rw [TauCeti.ChainComplex.cupCochain_apply]
  simp only [HomologicalComplex.id_f, Category.id_comp]
  rw [cyclesCross_iCycles_assoc,
    TauCeti.ChainComplex.ιTensorObj_tensorCochain_of_ne_left μ af bf hij hip,
    CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.comp_zero]

end Tensor

section Singular
variable (k : Type) [CommRing k] (X Y : TopCat.{0}) (R S M N P : ModuleCat.{0} k)

private theorem singularKronecker_cross_comparison (μ : M ⊗ N ⟶ P)
    (p q i j n : ℕ) (h : p + q = n) (hij : i + j = n)
    (a : X.singularCohomology R k M p) (b : Y.singularCohomology S k N q) :
    TopCat.singularHomologyCross X Y R S i j n hij ≫
      (X ⊗ Y).singularKronecker k n (TauCeti.singularCross k X Y μ p q n h a b) =
      homologyCross ((TopCat.toSSet.obj X).chainComplex R)
        ((TopCat.toSSet.obj Y).chainComplex S) i j n hij ≫
      TauCeti.ChainComplex.kronecker k
        (HomologicalComplex.tensorObj ((TopCat.toSSet.obj X).chainComplex R)
          ((TopCat.toSSet.obj Y).chainComplex S)) P n
        (TauCeti.ChainComplex.cup k (𝟙 _) μ p q n h a b) := by
  let A := (TopCat.toSSet.obj X).chainComplex R
  let B := (TopCat.toSSet.obj Y).chainComplex S
  have hc := TauCeti.ChainComplex.cup_precomp (𝟙 (HomologicalComplex.tensorObj A B)) μ
    (TopCat.alexanderWhitney X Y R S) p q n h a b
  rw [Category.comp_id] at hc
  have hk := TauCeti.ChainComplex.kronecker_naturality (k := k)
    (X := HomologicalComplex.tensorObj A B) (Y := P) (TopCat.alexanderWhitney X Y R S) n
    (TauCeti.ChainComplex.cup k (𝟙 (HomologicalComplex.tensorObj A B)) μ p q n h a b)
  have he : (X ⊗ Y).singularKronecker k n
      (TauCeti.singularCross k X Y μ p q n h a b) =
      homologyMap (TopCat.alexanderWhitney X Y R S) n ≫
        TauCeti.ChainComplex.kronecker k (HomologicalComplex.tensorObj A B) P n
          (TauCeti.ChainComplex.cup k (𝟙 (HomologicalComplex.tensorObj A B)) μ p q n h a b) := by
    rw [TopCat.singularKronecker_def, TauCeti.singularCross_def]
    exact (congrArg (TauCeti.ChainComplex.kronecker k _ P n) hc).trans hk
  let K := TauCeti.ChainComplex.kronecker k (HomologicalComplex.tensorObj A B) P n
    (TauCeti.ChainComplex.cup k (𝟙 (HomologicalComplex.tensorObj A B)) μ p q n h a b)
  exact (congrArg (TopCat.singularHomologyCross X Y R S i j n hij ≫ ·) he).trans
    ((Category.assoc _ _ K).symm.trans
      ((congrArg (· ≫ K)
        (TopCat.singularHomologyCross_comp_homologyMap_alexanderWhitney X Y R S i j n hij))))

/-- Actual singular external products evaluate on matching homology cross products by pairing
factor evaluations. All chain and target coefficients may be arbitrary modules over a
commutative ring; no field, finiteness or flatness assumption is needed. -/
theorem singularKronecker_cross (μ : M ⊗ N ⟶ P) (p q n : ℕ) (h : p + q = n)
    (a : X.singularCohomology R k M p) (b : Y.singularCohomology S k N q) :
    TopCat.singularHomologyCross X Y R S p q n h ≫
      (X ⊗ Y).singularKronecker k n (TauCeti.singularCross k X Y μ p q n h a b) =
      (X.singularKronecker k p a ⊗ₘ Y.singularKronecker k q b) ≫ μ := by
  rw [TopCat.singularKronecker_def X k p, TopCat.singularKronecker_def Y k q]
  exact (singularKronecker_cross_comparison k X Y R S M N P μ p q p q n h h a b).trans
    (kronecker_tensorCup k _ _ M N P μ p q n h a b)

/-- A singular external product evaluates to zero on a homology cross product of a different
bidegree, on the original singular complexes and for arbitrary module coefficients. -/
theorem singularKronecker_cross_of_ne (μ : M ⊗ N ⟶ P)
    (p q i j n : ℕ) (h : p + q = n) (hij : i + j = n) (hip : i ≠ p)
    (a : X.singularCohomology R k M p) (b : Y.singularCohomology S k N q) :
    TopCat.singularHomologyCross X Y R S i j n hij ≫
      (X ⊗ Y).singularKronecker k n (TauCeti.singularCross k X Y μ p q n h a b) = 0 :=
  (singularKronecker_cross_comparison k X Y R S M N P μ p q i j n h hij a b).trans
    (kronecker_tensorCup_of_ne k _ _ M N P μ p q i j n h hij hip a b)
end Singular
end Smoothability
