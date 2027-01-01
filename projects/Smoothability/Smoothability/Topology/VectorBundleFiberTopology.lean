/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.Algebra.Group.Basic

/-! # Topological module operations on the original vector-bundle fibres -/

public section
noncomputable section

open Bundle

namespace Smoothability

variable (k : Type*) [NontriviallyNormedField k]
  {B : Type*} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace k F]
  (E : B → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module k (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [hV : VectorBundle k F E]

include hV

/-- Scalar multiplication is continuous for the original fibre topology. -/
theorem vectorBundle_fiber_continuousSMul (x : B) : ContinuousSMul k (E x) := by
  let e := (trivializationAt F E x).continuousLinearEquivAt k x
    (mem_baseSet_trivializationAt F E x)
  exact e.toHomeomorph.isInducing.continuousSMul continuous_id (map_smul e _ _)

/-- Addition and negation are continuous for the original fibre topology. -/
theorem vectorBundle_fiber_isTopologicalAddGroup (x : B) : IsTopologicalAddGroup (E x) := by
  let e := (trivializationAt F E x).continuousLinearEquivAt k x
    (mem_baseSet_trivializationAt F E x)
  exact e.toHomeomorph.isInducing.isTopologicalAddGroup e.toLinearEquiv.toAddEquiv.toAddMonoidHom

end Smoothability
