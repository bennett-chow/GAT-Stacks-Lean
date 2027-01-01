/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars

/-! # Restriction of scalars for smooth maps in the original charts -/

public section

open Set
open scoped Manifold ContDiff

namespace Smoothability

variable (k K : Type*) [NontriviallyNormedField k] [NontriviallyNormedField K]
  [NormedAlgebra k K]
  {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace k E] [NormedSpace K E] [IsScalarTower k K E]
  [NormedSpace k F] [NormedSpace K F] [IsScalarTower k K F]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace F N]
  {n : ℕ∞ω} {f : M → N} {s : Set M} {x : M}

/-- Restricting the scalar field preserves differentiability in the same actual charts. -/
theorem contMDiffWithinAt_restrictScalars
    (h : ContMDiffWithinAt 𝓘(K, E) 𝓘(K, F) n f s x) :
    ContMDiffWithinAt 𝓘(k, E) 𝓘(k, F) n f s x := by
  rw [contMDiffWithinAt_iff] at h ⊢
  exact ⟨h.1, h.2.restrict_scalars k⟩

/-- Restriction of scalars preserves smoothness on an arbitrary set, without changing charts. -/
theorem contMDiffOn_restrictScalars
    (h : ContMDiffOn 𝓘(K, E) 𝓘(K, F) n f s) :
    ContMDiffOn 𝓘(k, E) 𝓘(k, F) n f s :=
  fun x hx => contMDiffWithinAt_restrictScalars k K (h x hx)

/-- Restriction of scalars preserves a globally smooth map on the original manifolds. -/
theorem contMDiff_restrictScalars (h : ContMDiff 𝓘(K, E) 𝓘(K, F) n f) :
    ContMDiff 𝓘(k, E) 𝓘(k, F) n f :=
  fun x => contMDiffWithinAt_restrictScalars k K (h x)

end Smoothability
