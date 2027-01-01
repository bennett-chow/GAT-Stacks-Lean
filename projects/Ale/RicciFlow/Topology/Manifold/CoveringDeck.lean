/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.CoveringAtlas
import Mathlib.Geometry.Manifold.Diffeomorph

/-! # Smoothness of actual covering deck homeomorphisms

A homeomorphism commuting with a local-homeomorphism projection is smooth
for the canonical covering manifold atlas. Its inverse is smooth for the
same reason. This reuses the actual smooth lifting theorem.
-/

noncomputable section
open scoped Manifold ContDiff
namespace IsLocalHomeomorph
open DifferentialGeometry.Topology.Manifold
variable {E H M C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace C] {p : C → M}

/-- The actual deck homeomorphism is a diffeomorphism for the canonical
covering manifold structure. No smoothness of the deck map is assumed. -/
def deckDiffeomorph (hp : IsLocalHomeomorph p) (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ M] (d : C ≃ₜ C) (hd : ∀ x, p (d x) = p x) :
    letI := coveringChartedSpace (H := H) hp
    Diffeomorph I I C C ∞ := by
  let := coveringChartedSpace (H := H) hp
  have hi (x : C) : p (d.symm x) = p x := by
    rw [← hd (d.symm x), d.apply_symm_apply]
  refine { toEquiv := d.toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · intro x
    apply covering_lift_contMDiffAt hp I d.continuous.continuousAt
    simpa only [Function.comp_def, hd] using (covering_projection_contMDiff hp I) x
  · intro x
    apply covering_lift_contMDiffAt hp I d.symm.continuous.continuousAt
    simpa only [Function.comp_def, hi] using (covering_projection_contMDiff hp I) x

end IsLocalHomeomorph
