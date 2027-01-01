/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.ExponentialGeneration
import RicciFlow.Geometry.LieGroup.OneParameterHom

/-! # Uniqueness of smooth group homomorphisms from their differential

On a connected finite-dimensional real Lie group, equality of the actual
identity differentials implies equality of smooth homomorphisms. The proof
uses naturality and algebraic generation by the actual exponential.
-/

noncomputable section
open scoped Manifold ContDiff

namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless] [PreconnectedSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
  [LieGroup I' ∞ G'] [T2Space G'] [BoundarylessManifold I' G']
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Smooth homomorphisms from a connected finite-dimensional Lie group are
determined by their actual differential at the identity. The target may have
an infinite-dimensional complete model. -/
theorem hom_eq_of_homTangentMap_eq (f g : G →* G')
    (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I I' ∞ g)
    (hd : homTangentMap (I := I) (I' := I') f = homTangentMap (I := I) (I' := I') g) :
    f = g := by
  apply MonoidHom.eq_of_eqOn_dense (closure_range_exp_eq_top (I := I) (G := G))
  rintro _ ⟨v, rfl⟩
  rw [map_exp f hf, map_exp g hg, hd]

/-- The identity differential is injective on the subtype of smooth group
homomorphisms with connected finite-dimensional source. -/
theorem homTangentMap_injective :
    Function.Injective (fun f : {f : G →* G' // ContMDiff I I' ∞ f} =>
      homTangentMap (I := I) (I' := I') f.val) := by
  intro f g h
  exact Subtype.ext (hom_eq_of_homTangentMap_eq f.val g.val f.property g.property h)

end LieGroup
