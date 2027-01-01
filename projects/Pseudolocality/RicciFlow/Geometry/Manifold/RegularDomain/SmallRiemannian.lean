/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.RegularDomain.Riemannian
import RicciFlow.Geometry.Manifold.SmallModel
import DifferentialGeometry.Topology.Manifold.SmoothOrientationComposition

/-! # Compact Dirichlet domains without a restriction on the ambient universe -/
noncomputable section
open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Manifold
variable {E H : Type} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The compact smooth domain may be chosen in `Type`, even when the ambient
manifold lies in a larger universe. Its actual inclusion map is a closed embedding,
contains the test support in its manifold interior, and pulls back the ambient metric. -/
theorem exists_small_compact_riemannian_domain
    (g : SmoothRiemannianMetric I M) {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ m : ℕ, Module.finrank ℝ E = m + 1 ∧
      ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
        (_ : ChartedSpace (EuclideanHalfSpace (m + 1)) N)
        (_ : IsManifold (modelWithCornersEuclideanHalfSpace (m + 1)) ∞ N)
        (j : N → M),
      Topology.IsClosedEmbedding j ∧ Set.range j ⊆ U ∧
      ContMDiff (modelWithCornersEuclideanHalfSpace (m + 1)) I ∞ j ∧
      (∀ x, Function.Bijective (mfderiv (modelWithCornersEuclideanHalfSpace (m + 1)) I j x)) ∧
      (∀ x ∈ K, ∃ y : N, j y = x ∧
        (modelWithCornersEuclideanHalfSpace (m + 1)).IsInteriorPoint y) ∧
      ∃ gN : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace (m + 1)) N,
      ∀ (x : N) (v w : TangentSpace (modelWithCornersEuclideanHalfSpace (m + 1)) x),
        gN.inner x v w = g.inner (j x)
          (mfderiv (modelWithCornersEuclideanHalfSpace (m + 1)) I j x v)
          (mfderiv (modelWithCornersEuclideanHalfSpace (m + 1)) I j x w) := by
  obtain ⟨P, ht, hc, hm, hT, hS, ⟨Φ⟩⟩ := exists_small_diffeomorphic_manifold (M := M) I
  let := ht
  let := hc
  let := hm
  let := hT
  let := hS
  let gP := g.pullback Φ Φ.contMDiff
    (fun x => (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective)
  obtain ⟨m, hdim, D, hD, hDU, hKD, charts, smooth, hi, hb, hinterior, _⟩ :=
    exists_compact_riemannian_domain gP (Φ.toHomeomorph.isCompact_preimage.mpr hK)
      (hU.preimage Φ.continuous) (preimage_mono hKU)
  let : ChartedSpace (EuclideanHalfSpace (m + 1)) D := charts
  let : IsManifold (modelWithCornersEuclideanHalfSpace (m + 1)) ∞ D := smooth
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let j : D → M := Φ ∘ Subtype.val
  have hj : ContMDiff (modelWithCornersEuclideanHalfSpace (m + 1)) I ∞ j :=
    Φ.contMDiff.comp hi
  have hjb (x : D) : Function.Bijective
      (mfderiv (modelWithCornersEuclideanHalfSpace (m + 1)) I j x) :=
    DifferentialGeometry.Topology.Manifold.bijective_mfderiv_comp
      (modelWithCornersEuclideanHalfSpace (m + 1)) I I Subtype.val Φ hi Φ.contMDiff hb
      (fun y => (Φ.mfderivToContinuousLinearEquiv (by simp) y).bijective) x
  refine ⟨m, hdim, D, inferInstance, inferInstance, inferInstance, charts, smooth,
    j, hj.continuous.isClosedEmbedding (Φ.injective.comp Subtype.val_injective), ?_,
    hj, hjb, ?_, g.pullback j hj (fun x => (hjb x).1), ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hDU x.property
  · intro x hx
    have hy : Φ.symm x ∈ interior D := hKD (by simpa using hx)
    refine ⟨⟨Φ.symm x, interior_subset hy⟩, Φ.apply_symm_apply x, ?_⟩
    exact (hinterior _).mpr hy
  · intro x v w
    rfl
end RicciFlow.Geometry.Manifold
