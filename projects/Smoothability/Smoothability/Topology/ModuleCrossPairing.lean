/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleCrossProduct
public import Smoothability.Topology.ModuleHomologyCross
public import Smoothability.Topology.ModuleCrossEvaluation

/-! # Evaluation of ring-valued external products

The original projection-cup cross product pairs with the original shuffle homology cross
product by multiplying factor evaluations. Coefficient-unit changes are proved explicitly.
-/

public section
open CategoryTheory Limits MonoidalCategory HomologicalComplex AlgebraicTopology
open scoped TensorProduct
namespace Smoothability
noncomputable section
variable (k : Type) [CommRing k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private theorem singularModuleCross_coefficient_unitor (p q n : ℕ) (h : p + q = n)
    (a : singularModuleCohomology k p X) (b : singularModuleCohomology k q Y) :
    singularModuleCross k p q n h a b =
      homologyMap
        ((TauCeti.ChainComplex.linearYonedaFunctor k (ModuleCat.of k k)).map
          (((SSet.chainComplexFunctor.{0} (ModuleCat.{0} k)).map (λ_ (ModuleCat.of k k)).inv).app
            (TopCat.toSSet.obj (TopCat.of (X × Y)))).op) n
        (TauCeti.singularCross k (TopCat.of X) (TopCat.of Y)
          (λ_ (ModuleCat.of k k)).hom p q n h a b) := by
  let R := ModuleCat.of k k
  let W := TopCat.of (X × Y)
  let f := (((SSet.chainComplexFunctor.{0} (ModuleCat.{0} k)).map (λ_ R).inv).app
    (TopCat.toSSet.obj W))
  have hd : f ≫ W.alexanderWhitneyDiagonal (𝟙 (R ⊗ R)) =
      W.alexanderWhitneyDiagonal (λ_ R).inv := by
    have hid := congrArg (fun η => η.app (TopCat.toSSet.obj W))
      ((SSet.chainComplexFunctor.{0} (ModuleCat.{0} k)).map_id (R ⊗ R))
    have hz : (((SSet.chainComplexFunctor.{0} (ModuleCat.{0} k)).map
        (𝟙 (R ⊗ R))).app (TopCat.toSSet.obj W)) = 𝟙 _ := hid
    unfold f
    rw [TauCeti.alexanderWhitneyDiagonal_def, TauCeti.alexanderWhitneyDiagonal_def]
    exact congrArg (fun g =>
      (((SSet.chainComplexFunctor.{0} (ModuleCat.{0} k)).map (λ_ R).inv).app
        (TopCat.toSSet.obj W)) ≫ g ≫
        SSet.chainComplexMap (TopCat.toSSet.map
          (CartesianMonoidalCategory.lift (𝟙 W) (𝟙 W))) (R ⊗ R) ≫
        TopCat.alexanderWhitney W W R R) hz |>.trans (by rfl)
  have hc := TauCeti.ChainComplex.cup_precomp (W.alexanderWhitneyDiagonal (𝟙 (R ⊗ R)))
    (λ_ R).hom f p q n h
    (singularModuleCohomologyMap k p (ContinuousMap.fst : C(X × Y, X)) a)
    (singularModuleCohomologyMap k q (ContinuousMap.snd : C(X × Y, Y)) b)
  rw [hd] at hc
  rw [TauCeti.singularCross_eq_singularCup, singularModuleCross_apply,
    singularModuleCup, TauCeti.singularCup_def, TauCeti.singularCup_def]
  exact hc

private theorem singularModuleCross_kronecker_comparison
    (p q i j n : ℕ) (h : p + q = n) (hij : i + j = n)
    (a : singularModuleCohomology k p X) (b : singularModuleCohomology k q Y) :
    ModuleCat.ofHom (singularModuleHomologyCross k i j n hij) ≫
      (TopCat.of (X × Y)).singularKronecker k n (singularModuleCross k p q n h a b) =
      TopCat.singularHomologyCross (TopCat.of X) (TopCat.of Y)
        (ModuleCat.of k k) (ModuleCat.of k k) i j n hij ≫
      (TopCat.of (X × Y)).singularKronecker k n
        (TauCeti.singularCross k (TopCat.of X) (TopCat.of Y)
          (λ_ (ModuleCat.of k k)).hom p q n h a b) := by
  let R := ModuleCat.of k k
  let W := TopCat.of (X × Y)
  let f := (((SSet.chainComplexFunctor.{0} (ModuleCat.{0} k)).map (λ_ R).inv).app
    (TopCat.toSSet.obj W))
  let g := ((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).map (λ_ R).hom).app W
  let c := TauCeti.singularCross k (TopCat.of X) (TopCat.of Y) (λ_ R).hom p q n h a b
  have he : W.singularKronecker k n (singularModuleCross k p q n h a b) =
      homologyMap f n ≫ W.singularKronecker k n c := by
    rw [TopCat.singularKronecker_def, TopCat.singularKronecker_def,
      singularModuleCross_coefficient_unitor]
    exact TauCeti.ChainComplex.kronecker_naturality f n c
  have hgf : g ≫ homologyMap f n = 𝟙 _ := by
    exact (((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).mapIso (λ_ R)).app W).hom_inv_id
  let H := TopCat.singularHomologyCross (TopCat.of X) (TopCat.of Y) R R i j n hij
  change (H ≫ g) ≫ W.singularKronecker k n (singularModuleCross k p q n h a b) =
    H ≫ W.singularKronecker k n c
  let K := W.singularKronecker k n c
  exact (congrArg ((H ≫ g) ≫ ·) he).trans
    ((Category.assoc H g (homologyMap f n ≫ K)).trans
      (congrArg (H ≫ ·) ((Category.assoc g (homologyMap f n) K).symm.trans
        ((congrArg (· ≫ K) hgf).trans (Category.id_comp K)))))

/-- On matching bidegrees, evaluating the original external product on the original
homology cross product multiplies the two factor evaluations, over any commutative ring. -/
theorem singularModuleEvaluation_cross (p q n : ℕ) (h : p + q = n)
    (a : singularModuleCohomology k p X) (b : singularModuleCohomology k q Y)
    (c : singularModuleHomology k p X) (d : singularModuleHomology k q Y) :
    singularModuleEvaluation k n (singularModuleCross k p q n h a b)
        (singularModuleHomologyCross k p q n h (c ⊗ₜ[k] d)) =
      singularModuleEvaluation k p a c * singularModuleEvaluation k q b d := by
  have he := (singularModuleCross_kronecker_comparison k p q p q n h h a b).trans
    (singularKronecker_cross k (TopCat.of X) (TopCat.of Y)
      (ModuleCat.of k k) (ModuleCat.of k k) (ModuleCat.of k k) (ModuleCat.of k k)
      (ModuleCat.of k k) (λ_ (ModuleCat.of k k)).hom p q n h a b)
  exact congrArg (fun f => f (c ⊗ₜ[k] d)) he

/-- An external product evaluates to zero on original homological cross products
of a different bidegree. No field or finite-dimensionality assumption is needed. -/
theorem singularModuleEvaluation_cross_of_ne (p q i j n : ℕ)
    (h : p + q = n) (hij : i + j = n) (hip : i ≠ p)
    (a : singularModuleCohomology k p X) (b : singularModuleCohomology k q Y)
    (c : singularModuleHomology k i X) (d : singularModuleHomology k j Y) :
    singularModuleEvaluation k n (singularModuleCross k p q n h a b)
        (singularModuleHomologyCross k i j n hij (c ⊗ₜ[k] d)) = 0 := by
  have he := (singularModuleCross_kronecker_comparison k p q i j n h hij a b).trans
    (singularKronecker_cross_of_ne k (TopCat.of X) (TopCat.of Y)
      (ModuleCat.of k k) (ModuleCat.of k k) (ModuleCat.of k k) (ModuleCat.of k k)
      (ModuleCat.of k k) (λ_ (ModuleCat.of k k)).hom p q i j n h hij hip a b)
  exact congrArg (fun f => f (c ⊗ₜ[k] d)) he

end
end Smoothability
