/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-! # A small-coefficient interface to the existing singular homology functor

These are abbreviations and maps of the ordinary singular chain complex with
coefficients in the ring itself. They introduce no alternative homology theory.
-/

public section
noncomputable section

open CategoryTheory AlgebraicTopology
open scoped ContinuousMap

namespace Smoothability

/-- Ordinary singular homology with coefficients in the displayed commutative ring. -/
abbrev singularModuleHomology (k : Type) [CommRing k] (n : ℕ)
    (X : Type) [TopologicalSpace X] : ModuleCat.{0} k :=
  ((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj (TopCat.of X)

variable (k : Type) [CommRing k] (n : ℕ)
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The map induced by the original continuous map on ordinary singular homology. -/
@[expose] def singularModuleHomologyMap (f : C(X, Y)) :
    singularModuleHomology k n X →ₗ[k] singularModuleHomology k n Y :=
  (((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map
    (TopCat.ofHom f)).hom

@[simp]
theorem singularModuleHomologyMap_comp (f : C(X, Y)) (g : C(Y, Z)) :
    singularModuleHomologyMap k n (g.comp f) =
      (singularModuleHomologyMap k n g).comp (singularModuleHomologyMap k n f) := by
  exact congrArg ModuleCat.Hom.hom
    (((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map_comp
      (TopCat.ofHom f) (TopCat.ofHom g))

/-- Homotopy invariance through the actual maps of the displayed homotopy equivalence. -/
@[expose] def singularModuleHomologyHomotopyEquiv (e : X ≃ₕ Y) :
    singularModuleHomology k n X ≃ₗ[k] singularModuleHomology k n Y :=
  (e.singularHomologyIso (ModuleCat.of k k) n).toLinearEquiv

/-- The homology equivalence uses the original forward map of the homotopy equivalence. -/
@[simp]
theorem singularModuleHomologyHomotopyEquiv_apply (e : X ≃ₕ Y)
    (a : singularModuleHomology k n X) :
    singularModuleHomologyHomotopyEquiv k n e a =
      singularModuleHomologyMap k n e.toFun a := by
  change (e.singularHomologyIso (ModuleCat.of k k) n).hom a = _
  rw [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom]
  rfl

/-- The inverse homology equivalence uses the original homotopy inverse map. -/
@[simp]
theorem singularModuleHomologyHomotopyEquiv_symm_apply (e : X ≃ₕ Y)
    (a : singularModuleHomology k n Y) :
    (singularModuleHomologyHomotopyEquiv k n e).symm a =
      singularModuleHomologyMap k n e.invFun a := by
  change (e.singularHomologyIso (ModuleCat.of k k) n).inv a = _
  rw [ContinuousMap.HomotopyEquiv.singularHomologyIso_inv]
  rfl

/-- Conjugating an endomorphism by a homotopy equivalence conjugates its actual homology map. -/
theorem singularModuleHomologyMap_conjugate (e : X ≃ₕ Y) (f : C(X, X))
    (a : singularModuleHomology k n X) :
    singularModuleHomologyMap k n (e.toFun.comp (f.comp e.invFun))
        (singularModuleHomologyHomotopyEquiv k n e a) =
      singularModuleHomologyHomotopyEquiv k n e (singularModuleHomologyMap k n f a) := by
  rw [singularModuleHomologyMap_comp, singularModuleHomologyMap_comp]
  change singularModuleHomologyMap k n e.toFun
    (singularModuleHomologyMap k n f
      (singularModuleHomologyMap k n e.invFun
        (singularModuleHomologyHomotopyEquiv k n e a))) = _
  rw [← singularModuleHomologyHomotopyEquiv_symm_apply, LinearEquiv.symm_apply_apply,
    singularModuleHomologyHomotopyEquiv_apply]

/-- Homeomorphism invariance, with the original homeomorphism as its induced map. -/
@[expose] def singularModuleHomologyHomeomorph (e : X ≃ₜ Y) :
    singularModuleHomology k n X ≃ₗ[k] singularModuleHomology k n Y :=
  singularModuleHomologyHomotopyEquiv k n e.toHomotopyEquiv

@[simp]
theorem singularModuleHomologyHomeomorph_apply (e : X ≃ₜ Y)
    (a : singularModuleHomology k n X) :
    singularModuleHomologyHomeomorph k n e a =
      singularModuleHomologyMap k n (ContinuousMap.ofClass e) a := by
  change (e.toHomotopyEquiv.singularHomologyIso (ModuleCat.of k k) n).hom a = _
  rw [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom]
  rfl

end Smoothability
