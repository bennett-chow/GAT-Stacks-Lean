/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Comap

/-!
# Smooth structures on a fixed topological space

Smoothability quantifies over a new charted-space structure compatible with the
given topology. It does not assert compatibility with any preselected atlas.
Pulling back charts along a local homeomorphism preserves this existence property.
-/

@[expose] public section

open scoped Manifold ContDiff

namespace Smoothability

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- A fixed topological space admits a smooth atlas with model `I`. -/
def Smoothable (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] : Prop :=
  ∃ cs : ChartedSpace H M, @IsManifold ℝ _ E _ _ H _ I ∞ M _ cs

variable {I : ModelWithCorners ℝ E H}
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- An existing smooth atlas supplies a smoothing of its underlying topology. -/
theorem smoothable_of_isManifold [ChartedSpace H M] [IsManifold I ∞ M] : Smoothable I M :=
  ⟨inferInstance, inferInstance⟩

/-- A local homeomorphism pulls back a smoothing of its target. -/
theorem Smoothable.of_isLocalHomeomorph (hN : Smoothable I N) {f : M → N}
    (hf : IsLocalHomeomorph f) : Smoothable I M := by
  obtain ⟨cs, hcs⟩ := hN
  let := cs
  let := hcs
  exact ⟨hf.chartedSpaceComap, hf.isManifold_chartedSpaceComap⟩

/-- Smoothability is invariant under a homeomorphism of the fixed topologies. -/
theorem smoothable_homeomorph_iff (h : M ≃ₜ N) : Smoothable I M ↔ Smoothable I N :=
  ⟨fun hM => hM.of_isLocalHomeomorph h.symm.isLocalHomeomorph,
    fun hN => hN.of_isLocalHomeomorph h.isLocalHomeomorph⟩

end Smoothability
