/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleCohomology
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic

/-! # Actual homology cross products detect product-space cohomology

The cross product is the original shuffle map, followed only by the unit coefficient pairing.
Kunneth and actual Kronecker evaluation give an extensionality theorem over a field, without any
finite-dimensionality hypothesis or a substituted cohomology theory.
-/

public section
noncomputable section
open CategoryTheory Limits MonoidalCategory AlgebraicTopology
open scoped TensorProduct

namespace Smoothability
variable (k : Type) [CommRing k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Original singular homology cross product, with the coefficient tensor unit identified with k. -/
@[expose] def singularModuleHomologyCross (p q n : ℕ) (h : p + q = n) :
    singularModuleHomology k p X ⊗[k] singularModuleHomology k q Y →ₗ[k]
      singularModuleHomology k n (X × Y) :=
  (TopCat.singularHomologyCross (TopCat.of X) (TopCat.of Y) (ModuleCat.of k k)
    (ModuleCat.of k k) p q n h ≫
      ((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).map (λ_ (ModuleCat.of k k)).hom).app
        (TopCat.of (X × Y))).hom

/-- Over a semisimple coefficient ring, linear maps on actual product homology agree if they
agree on every actual cross product. This is the original Kunneth theorem on pure tensors. -/
theorem singularModuleHomology_prod_hom_ext [IsSemisimpleRing k]
    {M : Type} [AddCommGroup M] [Module k M] (n : ℕ)
    (f g : singularModuleHomology k n (X × Y) →ₗ[k] M)
    (hfg : ∀ (p q : ℕ) (h : p + q = n)
      (a : singularModuleHomology k p X) (b : singularModuleHomology k q Y),
      f (singularModuleHomologyCross k p q n h (a ⊗ₜ[k] b)) =
        g (singularModuleHomologyCross k p q n h (a ⊗ₜ[k] b))) : f = g := by
  have he : ModuleCat.ofHom f = ModuleCat.ofHom g := by
    let e := TopCat.singularHomologyKunnethUnitIso (k := k) (TopCat.of X) (TopCat.of Y) n
    apply (cancel_epi e.hom).mp
    apply GradedObject.Monoidal.tensorObj_ext
    intro p q h
    change (GradedObject.Monoidal.ιTensorObj _ _ p q n h ≫ e.hom) ≫ _ =
      (GradedObject.Monoidal.ιTensorObj _ _ p q n h ≫ e.hom) ≫ _
    rw [TopCat.ι_singularHomologyKunnethUnitIso_hom]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext a b
    exact hfg p q h a b
  exact congrArg ModuleCat.Hom.hom he

end Smoothability

namespace Smoothability
variable (k : Type) [Field k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Actual cohomology classes on a product over a field are equal when their evaluations agree
on all original homological cross products. No finiteness assumption is required. -/
theorem singularModuleCohomology_prod_ext (n : ℕ)
    (a b : singularModuleCohomology k n (X × Y))
    (hab : ∀ (p q : ℕ) (h : p + q = n)
      (c : singularModuleHomology k p X) (d : singularModuleHomology k q Y),
      singularModuleEvaluation k n a (singularModuleHomologyCross k p q n h (c ⊗ₜ[k] d)) =
        singularModuleEvaluation k n b (singularModuleHomologyCross k p q n h (c ⊗ₜ[k] d))) :
    a = b := by
  apply (singularModuleEvaluationEquiv n k).injective
  simp only [singularModuleEvaluationEquiv_apply]
  exact singularModuleHomology_prod_hom_ext k n _ _ hab

/-- A product-space class is zero exactly when it evaluates to zero on all actual cross products. -/
theorem singularModuleCohomology_prod_eq_zero_iff (n : ℕ)
    (a : singularModuleCohomology k n (X × Y)) : a = 0 ↔
      ∀ (p q : ℕ) (h : p + q = n)
        (c : singularModuleHomology k p X) (d : singularModuleHomology k q Y),
        singularModuleEvaluation k n a (singularModuleHomologyCross k p q n h (c ⊗ₜ[k] d)) =
          0 := by
  constructor
  · rintro rfl p q h c d
    rw [map_zero, LinearMap.zero_apply]
  · intro ha
    apply singularModuleCohomology_prod_ext k n a 0
    intro p q h c d
    rw [ha p q h c d, map_zero, LinearMap.zero_apply]

end Smoothability
