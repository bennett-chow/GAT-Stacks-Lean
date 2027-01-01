/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Regular boundary through local defining functions

At every boundary point, a regular domain is locally the negative sublevel set
of a scalar defining function with nonzero differential. The regularity index
records C1 or smooth boundary without changing the actual set. Empty boundaries
are allowed, as required by the pseudolocality isoperimetric test class.
-/
set_option autoImplicit false
noncomputable section
open Manifold Set
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The boundary has local regular scalar defining functions of the specified
regularity, with the domain occupying their negative side. -/
def HasRegularBoundary (I : ModelWithCorners ℝ E H) (k : WithTop ℕ∞) (Ω : Set M) : Prop :=
  ∀ x ∈ frontier Ω, ∃ (U : Set M) (f : M → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContMDiffOn I 𝓘(ℝ, ℝ) k f U ∧
      f x = 0 ∧ mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0 ∧
      ∀ y ∈ U, y ∈ Ω ↔ f y < 0

/-- Lowering regularity keeps the same boundary and defining-function witnesses. -/
theorem HasRegularBoundary.of_le {k l : WithTop ℕ∞} {Ω : Set M}
    (hΩ : HasRegularBoundary I k Ω) (hlk : l ≤ k) : HasRegularBoundary I l Ω := by
  intro x hx
  obtain ⟨U, f, hU, hxU, hf, hfx, hdf, hside⟩ := hΩ x hx
  exact ⟨U, f, hU, hxU, hf.of_le hlk, hfx, hdf, hside⟩

/-- A smooth regular boundary is C1 with the identical geometric witnesses. -/
theorem HasRegularBoundary.contDiff_one {Ω : Set M} (hΩ : HasRegularBoundary I ∞ Ω) :
    HasRegularBoundary I 1 Ω := hΩ.of_le (by simp)

end RicciFlow.Geometry.Manifold
