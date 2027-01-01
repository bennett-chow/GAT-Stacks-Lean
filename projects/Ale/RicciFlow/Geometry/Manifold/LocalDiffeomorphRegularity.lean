/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! # Lowering the regularity of actual local diffeomorphisms -/

open scoped Manifold
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {f : M → N} {x : M} {m n : WithTop ℕ∞}

/-- The same actual local inverse witnesses every lower regularity. -/
theorem IsLocalDiffeomorphAt.of_le (hf : IsLocalDiffeomorphAt I J n f x) (hmn : m ≤ n) :
    IsLocalDiffeomorphAt I J m f x := by
  obtain ⟨e, hx, he⟩ := hf
  exact ⟨{ e.toPartialEquiv with
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := e.contMDiffOn_toFun.of_le hmn
    contMDiffOn_invFun := e.contMDiffOn_invFun.of_le hmn }, hx, he⟩

/-- A local diffeomorphism retains that property at every lower regularity. -/
theorem IsLocalDiffeomorph.of_le (hf : IsLocalDiffeomorph I J n f) (hmn : m ≤ n) :
    IsLocalDiffeomorph I J m f := fun x => (hf x).of_le hmn
