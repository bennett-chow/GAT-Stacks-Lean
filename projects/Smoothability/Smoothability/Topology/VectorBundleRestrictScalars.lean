/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-! # Restriction of scalars of the original vector-bundle atlas -/

public section
noncomputable section

open Bundle

namespace Smoothability

variable (k K : Type*) [NontriviallyNormedField k] [NontriviallyNormedField K]
  [NormedAlgebra k K]
variable {B : Type*} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F]
  [NormedSpace K F] [NormedSpace k F] [IsScalarTower k K F]
  (E : B → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module K (E x)]
  [∀ x, Module k (E x)] [∀ x, IsScalarTower k K (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] in
/-- The original fibrewise-linear trivialization remains linear after scalar restriction. -/
theorem trivialization_isLinear_restrictScalars
    (e : Trivialization F (π F E)) [e.IsLinear K] : e.IsLinear k := by
  constructor
  intro x hx
  exact (((e.linear K hx).mk' _).restrictScalars k).isLinear

/-- Restriction of scalars preserves the actual total-space topology and every chart in the
original bundle atlas. -/
theorem vectorBundle_restrictScalars [VectorBundle K F E] : VectorBundle k F E := by
  let (e : Trivialization F (π F E)) [MemTrivializationAtlas e] : e.IsLinear k :=
    trivialization_isLinear_restrictScalars k K F E e
  refine ⟨fun e => inferInstance, ?_⟩
  intro e e' he he'
  have hc := Continuous.comp_continuousOn
    (ContinuousLinearMap.continuous_restrictScalars (𝕜 := K) (E := F) (F := F) k)
    (continuousOn_coordChange K e e')
  apply hc.congr
  intro x hx
  ext v
  exact (e.coordChangeL_apply (R := k) e' hx v).trans (e.coordChangeL_apply (R := K) e' hx v).symm

end Smoothability
