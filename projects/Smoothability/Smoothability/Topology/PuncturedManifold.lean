/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph

/-! # The induced manifold structure on the complement of a point -/

public section
noncomputable section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Smoothability

variable {M : Type*} [TopologicalSpace M] [T1Space M]

/-- The complement of a point in a T₁ space is an actual open subspace. -/
@[expose] def puncturedOpens (p : M) : Opens M := ⟨{p}ᶜ, isClosed_singleton.isOpen_compl⟩

instance puncturedChartedSpace {H : Type*} [TopologicalSpace H] [ChartedSpace H M] (p : M) :
    ChartedSpace H ↥({p}ᶜ : Set M) :=
  inferInstanceAs (ChartedSpace H (puncturedOpens p))

instance puncturedIsManifold {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    [ChartedSpace H M] {n : ℕ∞ω} [IsManifold I n M] (p : M) :
    IsManifold I n ↥({p}ᶜ : Set M) :=
  inferInstanceAs (IsManifold I n (puncturedOpens p))

end Smoothability
