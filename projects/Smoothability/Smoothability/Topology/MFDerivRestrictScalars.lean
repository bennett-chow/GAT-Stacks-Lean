/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ContMDiffRestrictScalars
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-! # The actual manifold derivative under restriction of scalars -/

public section

open Set
open scoped Manifold

namespace Smoothability

variable (k K : Type*) [NontriviallyNormedField k] [NontriviallyNormedField K]
  [NormedAlgebra k K]
  {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace k E] [NormedSpace K E] [IsScalarTower k K E]
  [NormedSpace k F] [NormedSpace K F] [IsScalarTower k K F]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace F N]
  {f : M → N} {s : Set M} {x : M}
  {f' : TangentSpace 𝓘(K, E) x →L[K] TangentSpace 𝓘(K, F) (f x)}

local instance (x : M) : Module k (TangentSpace 𝓘(K, E) x) := inferInstanceAs (Module k E)
local instance (y : N) : Module k (TangentSpace 𝓘(K, F) y) := inferInstanceAs (Module k F)
local instance (x : M) : IsScalarTower k K (TangentSpace 𝓘(K, E) x) :=
  inferInstanceAs (IsScalarTower k K E)
local instance (y : N) : IsScalarTower k K (TangentSpace 𝓘(K, F) y) :=
  inferInstanceAs (IsScalarTower k K F)

/-- The derivative within a set restricts scalars in the original charts and fibres. -/
theorem hasMFDerivWithinAt_restrictScalars
    (h : HasMFDerivWithinAt 𝓘(K, E) 𝓘(K, F) f s x f') :
    HasMFDerivWithinAt 𝓘(k, E) 𝓘(k, F) f s x (f'.restrictScalars k) := by
  exact ⟨h.1, h.2.restrictScalars k⟩

/-- The manifold derivative restricts scalars in the original charts and fibres. -/
theorem hasMFDerivAt_restrictScalars
    (h : HasMFDerivAt 𝓘(K, E) 𝓘(K, F) f x f') :
    HasMFDerivAt 𝓘(k, E) 𝓘(k, F) f x (f'.restrictScalars k) := by
  exact ⟨h.1, h.2.restrictScalars k⟩

/-- The actual real derivative of a complex-differentiable map is its original derivative
with scalars restricted, not an unrelated linear operator. -/
theorem mfderiv_restrictScalars_apply (h : MDifferentiableAt 𝓘(K, E) 𝓘(K, F) f x)
    (v : E) :
    mfderiv 𝓘(k, E) 𝓘(k, F) f x v = mfderiv 𝓘(K, E) 𝓘(K, F) f x v := by
  have heq := (hasMFDerivAt_restrictScalars k K h.hasMFDerivAt).mfderiv
  exact DFunLike.congr_fun heq v

end Smoothability
