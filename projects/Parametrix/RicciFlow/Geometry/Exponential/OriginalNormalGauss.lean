/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.OriginalNormalFrameAlgebra
import DifferentialGeometry.Geometry.Exponential.GaussLemma.Pullback

/-! # Gauss lemma for the actual original exponential in Euclidean frame coordinates -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace RicciFlow.Geometry.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

/-- Gauss lemma is unchanged by expressing the actual tangent vector in an
orthonormal frame. The original manifold model need not be an inner product space. -/
theorem originalNormalMap_gauss
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M)
    (horth : ∀ i j, (g p.1).inner p.2 (f i p) (f j p) = if i = j then 1 else 0)
    {v : F} (hv : originalNormalVector b f p v ∈ expDomain (g p.1) p.2) (w : F) :
    (g p.1).inner (originalNormalMap b f g p v)
      (mfderiv 𝓘(ℝ, F) I (originalNormalMap b f g p) v
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm v))
      (mfderiv 𝓘(ℝ, F) I (originalNormalMap b f g p) v
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm w)) = ⟪v, w⟫_ℝ := by
  let L : F →L[ℝ] E := ∑ i, (innerSL ℝ (b i)).smulRight (show E from f i p)
  have hL : (L : F → E) = fun u => (originalNormalVector b f p u : E) := by
    funext u
    simp only [L, sum_apply, originalNormalVector]
    rfl
  let X : E → M := fun u => expMap (g p.1) p.2 (show TangentSpace I p.2 from u)
  have hX : MDifferentiableAt 𝓘(ℝ, E) I X (L v) :=
    (contMDiffAt_expMap (g p.1) p.2 (by simpa only [hL] using hv)).mdifferentiableAt
      (by simp)
  have hY : originalNormalMap b f g p = X ∘ L := by
    funext u
    change expMap (g p.1) p.2 (originalNormalVector b f p u) = expMap (g p.1) p.2 (L u)
    rw [hL]
  have hD (u : F) :
      mfderiv 𝓘(ℝ, F) I (originalNormalMap b f g p) v
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm u) =
        mfderiv 𝓘(ℝ, E) I X (L v) (show E from L u) := by
    rw [hY]
    rw [mfderiv_comp_apply v hX ((L.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))]
    rw [mfderiv_eq_fderiv, L.fderiv]
    rfl
  rw [hD, hD]
  have hG := gauss_lemma (g p.1) p.2 hv (w := (originalNormalVector b f p w : E))
  rw [hL]
  exact hG.trans (originalNormalVector_inner b f g p horth v w)

end RicciFlow.Geometry.Exponential
