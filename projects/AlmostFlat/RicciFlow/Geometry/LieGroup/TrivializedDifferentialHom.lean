/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.MaurerCartan
import RicciFlow.Geometry.LieGroup.TrivializedDifferentialComp

/-! # Logarithmic differentials under actual group homomorphisms -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N]

/-- Postcomposing a development with a smooth group homomorphism applies its
actual identity differential to the logarithmic differential. -/
theorem leftTrivializedDifferential_hom_comp (φ : G →* G')
    (hφ : ContMDiff I I' ∞ φ) {F : N → G} {x : N}
    (hF : MDifferentiableAt J I F x) :
    leftTrivializedDifferential (I := I') (J := J) (φ ∘ F) x =
      (homTangentMap (I := I) (I' := I') φ).comp
        (leftTrivializedDifferential (I := I) (J := J) F x) := by
  rw [leftTrivializedDifferential_comp (hφ.mdifferentiableAt (by simp)) hF]
  ext v
  exact maurerCartan_mfderiv_hom φ hφ (F x) (mfderiv J I F x v)

end LieGroup
