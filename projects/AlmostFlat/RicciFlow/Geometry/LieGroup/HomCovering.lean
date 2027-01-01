/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.MaurerCartan
import RicciFlow.Geometry.Manifold.CoframeLocalDiffeomorph
import RicciFlow.Topology.Algebra.Group.LocalCovering

/-! # Covering homomorphisms from invertible identity differentials

The Maurer--Cartan identity propagates the actual invertible identity
differential to every point. Connectedness of the target then gives
surjectivity and the genuine covering property.
-/

noncomputable section
open Manifold
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [I.Boundaryless]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
  [LieGroup I' ∞ G'] [I'.Boundaryless]

/-- A smooth group homomorphism with an invertible actual identity derivative
is a local diffeomorphism at every point. -/
theorem isLocalDiffeomorph_of_homTangentMap_equiv (f : G →* G')
    (hf : ContMDiff I I' ∞ f) (A : E ≃L[ℝ] E')
    (hA : homTangentMap (I := I) (I' := I') f = A.toContinuousLinearMap) :
    IsLocalDiffeomorph I I' ∞ f := by
  apply isLocalDiffeomorph_of_coframe_pullback f hf
    (fun g => (maurerCartan (I := I) g).trans A) (maurerCartan (I := I'))
  intro g
  ext v
  exact (maurerCartan_mfderiv_hom f hf g v).trans
    (congrArg (fun T => T (maurerCartan (I := I) g v)) hA)

/-- An invertible actual identity derivative produces a surjective covering
homomorphism onto a connected Lie group. -/
theorem surjective_isCoveringMap_of_homTangentMap_equiv [PreconnectedSpace G']
    (f : G →* G') (hf : ContMDiff I I' ∞ f) (A : E ≃L[ℝ] E')
    (hA : homTangentMap (I := I) (I' := I') f = A.toContinuousLinearMap) :
    Function.Surjective f ∧ IsCoveringMap f := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : IsTopologicalGroup G' := topologicalGroup_of_lieGroup I' ∞
  have hlocal := (isLocalDiffeomorph_of_homTangentMap_equiv f hf A hA).isLocalHomeomorph
  exact ⟨f.surjective_of_isLocalHomeomorph hlocal, f.isCoveringMap_of_isLocalHomeomorph hlocal⟩

end LieGroup
