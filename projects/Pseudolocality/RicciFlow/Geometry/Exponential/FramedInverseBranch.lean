/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.ShortGeodesicKernel
import RicciFlow.Geometry.Exponential.BranchProfileBounds

/-! # Convert a framed inverse to the actual exponential energy branch -/
set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open RicciFlow.Analysis.Cutoff
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- Convert the same inverse map by the fixed orthonormal frame. -/
def framedInverseBranch (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) (p : M)
    (φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hφ : EqOn (intrinsicFramedExp g hg p) φ φ.source) : ExponentialInverseBranch g hg p := by
  let L : E ≃L[ℝ] E := (normalFrame g p).trans
    (tangentSpaceModelContinuousLinearEquiv (I := I) p)
  refine ⟨L.symm.toDiffeomorph.toPartialDiffeomorph.trans φ, ?_⟩
  intro v hv
  have he : normalFrame g p (L.symm v) =
      (tangentSpaceModelContinuousLinearEquiv (I := I) p).symm v := by
    apply (tangentSpaceModelContinuousLinearEquiv (I := I) p).injective
    exact L.apply_symm_apply v
  change expMapIntrinsic g hg p
    ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm v) = φ (L.symm v)
  rw [← he]
  exact hφ hv.2

/-- The conversion retains the inverse domain and the exact radial weight. -/
theorem framedInverseBranch_properties
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) (p : M)
    (φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hφ : EqOn (intrinsicFramedExp g hg p) φ φ.source) (r : ℝ) :
    let B := framedInverseBranch g hg p φ hφ
    B.dom = φ.target ∧
    (∀ z : E, tangentSpaceModelContinuousLinearEquiv (I := I) p (normalFrame g p z)
      ∈ B.hom.source ↔ z ∈ φ.source) ∧
    ∀ y : M, shortGeodesicWeight r (φ.invFun y) =
      smoothRelativeProfile ((16 / r ^ 2) * branchEnergy g B y) := by
  let L : E ≃L[ℝ] E := (normalFrame g p).trans
    (tangentSpaceModelContinuousLinearEquiv (I := I) p)
  refine ⟨?_, ?_, ?_⟩
  · ext y
    change (y ∈ φ.target ∧ φ.invFun y ∈ Set.univ) ↔ y ∈ φ.target
    simp only [mem_univ, and_true]
  · intro z
    change (L z ∈ Set.univ ∧ L.symm (L z) ∈ φ.source) ↔ z ∈ φ.source
    simp only [mem_univ, true_and, ContinuousLinearEquiv.symm_apply_apply]
  · intro y
    change smoothRelativeProfile (8 * ‖φ.invFun y‖ ^ 2 / r ^ 2) =
      smoothRelativeProfile ((16 / r ^ 2) * ((1 / 2 : ℝ) *
        g.inner p (normalFrame g p (φ.invFun y)) (normalFrame g p (φ.invFun y))))
    rw [normalFrame_normSq]
    congr 1
    ring

end RicciFlow.Geometry.Exponential
