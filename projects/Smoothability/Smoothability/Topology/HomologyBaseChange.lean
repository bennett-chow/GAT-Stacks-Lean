/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleHomology
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Localization.Rat
public import Mathlib.RingTheory.Flat.Localization

/-! # Flat change of coefficients for the actual singular homology functor -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicTopology
open scoped TensorProduct

namespace Smoothability

/-- An exact additive functor commutes with homology of the original chain complex. -/
@[expose] def chainHomologyMapFunctorIso
    {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    (K : ChainComplex C ℕ) (n : ℕ) :
    ((F.mapHomologicalComplex (.down ℕ)).obj K).homology n ≅ F.obj (K.homology n) :=
  (K.sc n).mapHomologyIso F

/-- Identify the restricted scalar structure used by `extendScalars` with the original algebra
structure on its tensor product. The map is the identity on pure tensors. -/
@[expose] def extendScalarsAlgebraIso (R S : Type) [CommRing R] [CommRing S]
    [Algebra R S] (M : ModuleCat.{0} R) :
    (ModuleCat.extendScalars (algebraMap R S)).obj M ≅ ModuleCat.of S (S ⊗[R] M) := by
  let E := (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S)
  let : IsScalarTower R S E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let c : E ≃ₗ[S] S := LinearEquiv.refl S S
  exact (TensorProduct.AlgebraTensorModule.congr c (LinearEquiv.refl R M)).toModuleIso

/-- Extension of scalars along a flat algebra commutes with actual singular homology.
The comparison is assembled from the chain-level coproduct comparison and exactness. -/
@[expose] def singularHomologyBaseChangeIso (R S : Type) [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (n : ℕ) (X : Type) [TopologicalSpace X] :
    ModuleCat.of S (S ⊗[R] singularModuleHomology R n X) ≅ singularModuleHomology S n X := by
  let F := ModuleCat.extendScalars.{0, 0, 0} (algebraMap R S)
  letI : PreservesFiniteLimits F :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
  letI : F.Additive := Functor.additive_of_preserves_binary_products F
  let K := ((singularChainComplexFunctor.{0} (ModuleCat.{0} R)).obj
    (ModuleCat.of R R)).obj (TopCat.of X)
  let e := (SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of R R)).app
    (TopCat.toSSet.obj (TopCat.of X))
  let r : F.obj (ModuleCat.of R R) ≅ ModuleCat.of S S :=
    extendScalarsAlgebraIso R S (ModuleCat.of R R) ≪≫
      (TensorProduct.AlgebraTensorModule.rid R S S).toModuleIso
  let e₀ := (extendScalarsAlgebraIso R S (K.homology n)).symm
  exact e₀ ≪≫ (chainHomologyMapFunctorIso F K n).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso e ≪≫
    (((singularHomologyFunctor.{0} (ModuleCat.{0} S) n).mapIso r).app (TopCat.of X))

/-- For a free integral homology group, rational dimension is its integral rank. -/
theorem singularHomology_rational_finrank (n : ℕ) (X : Type) [TopologicalSpace X]
    [Module.Free ℤ (singularModuleHomology ℤ n X)] :
    Module.finrank ℚ (singularModuleHomology ℚ n X) =
      Module.finrank ℤ (singularModuleHomology ℤ n X) := by
  let : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  rw [← (singularHomologyBaseChangeIso ℤ ℚ n X).toLinearEquiv.finrank_eq]
  exact Module.finrank_baseChange

end Smoothability
