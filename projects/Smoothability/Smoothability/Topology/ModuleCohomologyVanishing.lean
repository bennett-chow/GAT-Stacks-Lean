/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleFirstCohomology

/-! # Vanishing of actual field-valued cohomology and homology -/

public section
noncomputable section
open CategoryTheory Limits

namespace Smoothability

/-- Over a field, actual singular cohomology vanishes exactly when actual homology does.
The original Kronecker equivalence and separation by the full algebraic dual suffice; no
finite-dimensionality or manifold hypothesis is needed. -/
theorem singularModuleCohomology_isZero_iff (k : Type) [Field k]
    (X : Type) [TopologicalSpace X] (n : ℕ) :
    IsZero (singularModuleCohomology k n X) ↔ IsZero (singularModuleHomology k n X) := by
  constructor
  · intro h
    have : Subsingleton (singularModuleCohomology k n X) := ModuleCat.subsingleton_of_isZero h
    have : Subsingleton (Module.Dual k (singularModuleHomology k n X)) :=
      (singularModuleEvaluationEquiv n k).surjective.subsingleton
    have : Subsingleton (singularModuleHomology k n X) :=
      (Module.subsingleton_dual_iff k).mp inferInstance
    exact ModuleCat.isZero_of_subsingleton _
  · intro h
    have : Subsingleton (singularModuleHomology k n X) := ModuleCat.subsingleton_of_isZero h
    have : Subsingleton (singularModuleCohomology k n X) :=
      (singularModuleEvaluationEquiv n k).injective.subsingleton
    exact ModuleCat.isZero_of_subsingleton _

variable (k : Type) [Field k]

/-- First homology over a field vanishes on every simply connected space. -/
theorem isZero_singularModuleHomology_one_of_simplyConnected
    (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] :
    IsZero (singularModuleHomology k 1 X) :=
  (singularModuleCohomology_isZero_iff k X 1).mp
    (isZero_singularModuleCohomology_one_of_simplyConnected k X)

end Smoothability
