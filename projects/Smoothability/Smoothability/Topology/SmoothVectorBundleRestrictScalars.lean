/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.VectorBundleRestrictScalars
public import Smoothability.Topology.ContMDiffRestrictScalars
public import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! # Smooth scalar restriction of the original vector-bundle atlas -/

public section
noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace Smoothability

variable (k K : Type*) [NontriviallyNormedField k] [NontriviallyNormedField K]
  [NormedAlgebra k K]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace k EB] [NormedSpace K EB]
  [IsScalarTower k K EB]
  {B : Type*} [TopologicalSpace B] [ChartedSpace EB B]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace K F] [NormedSpace k F]
  [IsScalarTower k K F]
  (E : B → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module K (E x)]
  [∀ x, Module k (E x)] [∀ x, IsScalarTower k K (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle K F E]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F E 𝓘(K, EB)]

/-- Scalar restriction preserves the smooth original transition functions and
total-space topology. -/
theorem contMDiffVectorBundle_restrictScalars :
    let := vectorBundle_restrictScalars k K F E
    ContMDiffVectorBundle n F E 𝓘(k, EB) := by
  let := vectorBundle_restrictScalars k K F E
  constructor
  intro e e' he he'
  have hc := contMDiffOn_restrictScalars k K
    (contMDiffOn_coordChangeL (𝕜 := K) (IB := 𝓘(K, EB)) (n := n) e e')
  have hr := (ContinuousLinearMap.restrictScalarsL K F F k k).contMDiff.comp_contMDiffOn hc
  apply hr.congr
  intro x hx
  apply ContinuousLinearMap.ext
  intro v
  exact (e.coordChangeL_apply (R := k) e' hx v).trans
    (e.coordChangeL_apply (R := K) e' hx v).symm

end Smoothability
