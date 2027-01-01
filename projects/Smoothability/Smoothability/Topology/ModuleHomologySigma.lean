/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleHomology
public import TauCeti.AlgebraicTopology.Singular.Additivity
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-! # Actual homology of finite disjoint unions -/

public section
noncomputable section

open CategoryTheory Limits

namespace Smoothability

variable (k : Type) [CommRing k] (n : ℕ)
variable {ι : Type} [Finite ι] (X : ι → Type) [∀ i, TopologicalSpace (X i)]

/-- The finite direct-sum decomposition supplied by singular homology additivity. -/
@[expose] def singularModuleHomologySigmaEquiv :
    singularModuleHomology k n (Σ i, X i) ≃ₗ[k] (∀ i, singularModuleHomology k n (X i)) :=
  ((TauCeti.isColimitCofanSingularHomology (fun i => TopCat.of (X i))
    (ModuleCat.{0} k) (ModuleCat.of k k) n).coconePointUniqueUpToIso
      (biproduct.isColimit (fun i => singularModuleHomology k n (X i))) ≪≫
        ModuleCat.biproductIsoPi (fun i => singularModuleHomology k n (X i))).toLinearEquiv

/-- A finite disjoint union has vanishing homology whenever all its pieces do. -/
theorem singularModuleHomologySigma_subsingleton
    [∀ i, Subsingleton (singularModuleHomology k n (X i))] :
    Subsingleton (singularModuleHomology k n (Σ i, X i)) :=
  (singularModuleHomologySigmaEquiv k n X).injective.subsingleton

end Smoothability
