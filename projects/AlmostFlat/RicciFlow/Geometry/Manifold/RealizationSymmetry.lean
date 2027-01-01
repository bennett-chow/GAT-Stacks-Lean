/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CoframeConjugate
import RicciFlow.Geometry.Manifold.AtlasIdentity

/-! # Original coframe symmetries in the actual realization atlas

The original and realized manifolds have the same underlying points. The
actual C¹ identity carries a coframe symmetry to precisely the same map,
and the common realization charts prove that this map and its inverse are
smooth. The coefficient transformation is unchanged.
-/

noncomputable section
open Set Manifold
open scoped ContDiff Manifold
namespace DifferentialGeometry.Topology.Manifold
variable {P Q E H M ι κ : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ P H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- A coframe symmetry becomes smooth in the actual realization atlas,
with its forward map, inverse map, and coefficient transformation unchanged. -/
theorem exists_same_smooth_symmetry_of_realization
    (f : ι → PartialDiffeomorph I 𝓘(ℝ, Q) M Q 1)
    (hcover : ∀ x : M, ∃ i, x ∈ (f i).source)
    (omegaOld : ∀ x : M, TangentSpace I x →L[ℝ] E)
    (Φ : Diffeomorph I I M M 1) (A : E ≃L[ℝ] E)
    (hΦ : ∀ x, (omegaOld (Φ x)).comp (mfderiv I I Φ x) =
      A.toContinuousLinearMap.comp (omegaOld x)) :
    let _ := chartedSpaceOfOpenCover (fun i => (f i).toOpenPartialHomeomorph) hcover
    ∀ (omegaNew : ∀ x : M, TangentSpace 𝓘(ℝ, Q) x →L[ℝ] E),
      (∀ x, (omegaNew x).comp (mfderiv I 𝓘(ℝ, Q) (id : M → M) x) = omegaOld x) →
      ∀ (c : κ → PartialDiffeomorph 𝓘(ℝ, Q) 𝓘(ℝ, Q) M Q ∞),
        (∀ x : M, ∃ i, x ∈ (c i).source) →
        ∀ (theta : Q → Q →L[ℝ] E), ContDiff ℝ ∞ theta →
          (∀ i, ∀ z ∈ (c i).target, (theta z).IsInvertible) →
          (∀ i, ∀ x ∈ (c i).source,
            (theta (c i x)).comp (mfderiv 𝓘(ℝ, Q) 𝓘(ℝ, Q) (c i) x) = omegaNew x) →
          ∃ Ψ : Diffeomorph 𝓘(ℝ, Q) 𝓘(ℝ, Q) M M ∞,
            (Ψ : M → M) = Φ ∧ (Ψ.symm : M → M) = Φ.symm ∧
            ∀ x, (omegaNew (Ψ x)).comp (mfderiv 𝓘(ℝ, Q) 𝓘(ℝ, Q) Ψ x) =
              A.toContinuousLinearMap.comp (omegaNew x) := by
  let _ := chartedSpaceOfOpenCover (fun i => (f i).toOpenPartialHomeomorph) hcover
  dsimp only
  intro omegaNew hrel c hc theta htheta hinverse hchart
  obtain ⟨e, he, hei⟩ := exists_identity_diffeomorph_of_partialDiffeomorph_cover f hcover
  have hre : ∀ x, (omegaNew (e x)).comp (mfderiv I 𝓘(ℝ, Q) e x) = omegaOld x := by
    rw [he]
    exact hrel
  obtain ⟨Ψ, hΨ, hΨi, htransport⟩ := e.exists_smooth_conjugate_of_coframe_pullback
    Φ omegaOld omegaNew hre A hΦ c hc theta htheta hinverse hchart
  refine ⟨Ψ, ?_, ?_, htransport⟩
  · simpa only [he, hei, id_eq] using hΨ
  · simpa only [he, hei, id_eq] using hΨi

end DifferentialGeometry.Topology.Manifold
