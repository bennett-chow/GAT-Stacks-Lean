/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleCupLaws
public import Smoothability.Topology.SingularHomologyZeroPoint

/-! # The original constant-one cohomology class and evaluation on singular points -/

public section

open CategoryTheory Limits MonoidalCategory HomologicalComplex AlgebraicTopology
open scoped TensorProduct
noncomputable section
namespace Smoothability
variable (k : Type) [CommRing k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The original constant-one singular cocycle gives the multiplicative unit in degree zero. -/
@[expose] def singularModuleOne (X : Type) [TopologicalSpace X] : singularModuleCohomology k 0 X :=
  ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ 0
    ((TopCat.of X).constSingularCocycle k (𝟙 (ModuleCat.of k k)))

/-- The constant-one class is a left unit for the original singular cup product. -/
theorem singularModuleCup_one_left (n : ℕ) (a : singularModuleCohomology k n X) :
    singularModuleCup k 0 n n (Nat.zero_add n) (singularModuleOne k X) a = a := by
  exact TopCat.singularCup_constSingularCocycle_left (TopCat.of X) k
    (u := (λ_ (ModuleCat.of k k)).inv) (μ := (λ_ (ModuleCat.of k k)).hom)
    (e := 𝟙 (ModuleCat.of k k)) (η := 𝟙 (ModuleCat.of k k)) (by monoidal) (by monoidal)
    (Nat.zero_add n) a

/-- The constant-one class is a right unit for the original singular cup product. -/
theorem singularModuleCup_one_right (n : ℕ) (a : singularModuleCohomology k n X) :
    singularModuleCup k n 0 n (Nat.add_zero n) a (singularModuleOne k X) = a := by
  exact TopCat.singularCup_constSingularCocycle_right (TopCat.of X) k
    (u := (λ_ (ModuleCat.of k k)).inv) (μ := (λ_ (ModuleCat.of k k)).hom)
    (e := 𝟙 (ModuleCat.of k k)) (η := 𝟙 (ModuleCat.of k k)) (by monoidal) (by monoidal)
    (Nat.add_zero n) a

/-- The actual constant-one class evaluates to the coefficient of each original singular point. -/
theorem singularModuleOne_evaluation_point (x : X) (r : k) :
    singularModuleEvaluation k 0 (singularModuleOne k X)
      (singularHomologyZeroPoint k (TopCat.of X) x r) = r := by
  let R := ModuleCat.of k k
  let C := (TopCat.toSSet.obj (TopCat.of X)).chainComplex R
  let v : R ⟶ C.X 0 :=
    (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (TopCat.toSSetObj₀Equiv.symm x)
  let κ : C.homology 0 ⟶ R :=
    (TopCat.of X).singularKronecker k 0 (singularModuleOne k X)
  have hκ : C.homologyπ 0 ≫ κ = C.iCycles 0 ≫
      (TopCat.toSSet.obj (TopCat.of X)).constCochain (𝟙 R) := by
    exact (TopCat.singularKronecker_homologyπ (TopCat.of X) k 0
      ((TopCat.of X).constSingularCocycle k (𝟙 R))).trans
        (congrArg (C.iCycles 0 ≫ ·)
          (TopCat.iCycles_constSingularCocycle (TopCat.of X) k (𝟙 R)))
  have he : singularHomologyZeroPoint k (TopCat.of X) x ≫
      (TopCat.of X).singularKronecker k 0 (singularModuleOne k X) = 𝟙 R := by
    change (v ≫ inv (C.iCycles 0) ≫ C.homologyπ 0) ≫ κ = 𝟙 R
    simp only [Category.assoc]
    rw [hκ, IsIso.inv_hom_id_assoc]
    exact SSet.ιChainComplex_constCochain _ _ _
  exact ConcreteCategory.congr_hom he r

/-- Original point evaluations jointly detect degree-zero cohomology over any commutative ring. -/
theorem singularModuleCohomology_zero_ext (a b : singularModuleCohomology k 0 X)
    (hab : ∀ x : X,
      singularModuleEvaluation k 0 a (singularHomologyZeroPoint k (TopCat.of X) x 1) =
      singularModuleEvaluation k 0 b (singularHomologyZeroPoint k (TopCat.of X) x 1)) : a = b := by
  apply (TopCat.singularKronecker_bijective_zero (R := ModuleCat.of k k)
    (M := ModuleCat.of k k) (TopCat.of X) k).injective
  apply singularModuleHomology_zero_hom_ext k (TopCat.of X) (ModuleCat.of k k)
  intro x
  apply ModuleCat.hom_ext
  exact LinearMap.ext_ring (hab x)

/-- Pullback through the original continuous map preserves the actual unit class. -/
theorem singularModuleCohomologyMap_one (f : C(X, Y)) :
    singularModuleCohomologyMap k 0 f (singularModuleOne k Y) = singularModuleOne k X := by
  apply singularModuleCohomology_zero_ext k
  intro x
  rw [singularModuleEvaluation_natural]
  have hn := ConcreteCategory.congr_hom
    (singularHomologyZeroPoint_naturality k (TopCat.of X) (TopCat.ofHom f) x) 1
  change singularModuleHomologyMap k 0 f (singularHomologyZeroPoint k (TopCat.of X) x 1) =
    singularHomologyZeroPoint k (TopCat.of Y) (f x) 1 at hn
  rw [hn, singularModuleOne_evaluation_point, singularModuleOne_evaluation_point]

end Smoothability
