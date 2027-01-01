/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleHomology
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Integral

/-! # Removing the universe lift from the actual integral singular coefficients -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology DifferentialGeometry.Topology

namespace Smoothability

/-- The comparison is induced by the coefficient isomorphism `ULift ℤ ≃ₗ[ℤ] ℤ`.
Both sides are the same singular homology construction on the original space. -/
@[expose] def integralSingularHomologyModuleEquiv (n : ℕ) (X : Type)
    [TopologicalSpace X] :
    integralSingularHomology n X ≃ₗ[ℤ] singularModuleHomology ℤ n X :=
  (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) n).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app (TopCat.of X)).toLinearEquiv

/-- Naturality uses the original induced maps on the original spaces. -/
theorem integralSingularHomologyModuleEquiv_naturality (n : ℕ)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (a : integralSingularHomology n X) :
    integralSingularHomologyModuleEquiv n Y (integralSingularHomologyMap n f a) =
      singularModuleHomologyMap ℤ n f (integralSingularHomologyModuleEquiv n X a) := by
  exact ConcreteCategory.congr_hom
    (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) n).mapIso
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).hom.naturality
      (TopCat.ofHom f)) a

end Smoothability
