/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleCohomology
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import Mathlib.Algebra.Category.ModuleCat.Projective

/-! # Homotopy invariance and contractible-space vanishing for ordinary cohomology -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicTopology
open scoped ContinuousMap

namespace Smoothability

variable (k : Type) [CommRing k] (n : ℕ)
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The original maps of a homotopy equivalence give a contravariant cohomology equivalence. -/
@[expose] def singularModuleCohomologyHomotopyEquiv (e : X ≃ₕ Y) :
    singularModuleCohomology k n Y ≃ₗ[k] singularModuleCohomology k n X := by
  have := TopCat.isIso_singularCohomologyMap (TopCat.ofHom e.toFun) (TopCat.ofHom e.invFun)
    e.left_inv.some e.right_inv.some (ModuleCat.of k k) k (ModuleCat.of k k) n
  exact (asIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) (TopCat.ofHom e.toFun) n)).toLinearEquiv

/-- The cohomology equivalence is pullback by the displayed original map. -/
@[simp]
theorem singularModuleCohomologyHomotopyEquiv_apply (e : X ≃ₕ Y)
    (a : singularModuleCohomology k n Y) :
    singularModuleCohomologyHomotopyEquiv k n e a =
      singularModuleCohomologyMap k n e.toFun a := rfl

/-- Positive-degree cohomology of a contractible space vanishes over any commutative ring. -/
theorem isZero_singularModuleCohomology_contractible [ContractibleSpace X] (hn : n ≠ 0) :
    IsZero (singularModuleCohomology k n X) := by
  have hp (i : ℕ) :
      Projective (((singularHomologyFunctor (ModuleCat.{0} k) i).obj
        (ModuleCat.of k k)).obj (TopCat.of X)) := by
    have : Module.Projective k (((singularHomologyFunctor (ModuleCat.{0} k) i).obj
        (ModuleCat.of k k)).obj (TopCat.of X)) := Module.Projective.of_free
    exact ModuleCat.projective_of_categoryTheory_projective _
  let e := (TopCat.of X).singularKroneckerEquivOfProjectiveHomology
    (ModuleCat.of k k) (ModuleCat.of k k) n
  have hz := TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace
    (ModuleCat.of k k) (TopCat.of X) hn
  have : Subsingleton (singularModuleHomology k n X ⟶ ModuleCat.of k k) :=
    ⟨fun f g => hz.eq_of_src f g⟩
  exact (ModuleCat.isZero_of_subsingleton _).of_iso e.toModuleIso

end Smoothability
