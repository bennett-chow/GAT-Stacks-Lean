/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionMetricFrame
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionDeck

/-! # Constant orthogonal action on the actual lifted reduction frame

The actual differential of a deck map sends the lifted vector with coordinate
w to the lifted vector with coordinate g w. This follows from the exact
projection identity and injectivity of the actual covering differential.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace FiberBundle.SmoothCoframeAtlas
open DifferentialGeometry DifferentialGeometry.Topology.Manifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {ι : Type*} (A : SmoothCoframeAtlas I E (TangentSpace I : M → Type _) ι)
  (K : Subgroup (E ≃ₗᵢ[ℝ] E)) [Finite K]
  (hK : ∀ i j x, x ∈ A.domain i → x ∈ A.domain j →
    (A.coframe i x).symm.trans (A.coframe j x) ∈ K)

/-- The original subgroup acts on the actual global frame by the same
constant orthogonal map. No equivariance is assumed of the lifted frame. -/
theorem mfderiv_reductionDeck_frame :
    letI := coveringChartedSpace (H := H)
      (A.reductionCore_isCoveringMap K hK).isLocalHomeomorph
    letI := covering_isManifold (A.reductionCore_isCoveringMap K hK).isLocalHomeomorph I
    let p := (A.reductionCore K hK).proj
    ∀ e : ∀ z : (A.reductionCore K hK).TotalSpace, E ≃L[ℝ] TangentSpace I z,
      (∀ z w, mfderiv I I p z (e z w) = (A.reductionCoframe K hK z.1 z.2).symm w) →
      ∀ g : K, ∀ z w,
        mfderiv I I (A.reductionDeck K hK g) z (e z w) =
          e (A.reductionDeck K hK g z) ((g : E ≃ₗᵢ[ℝ] E) w) := by
  let hp := (A.reductionCore_isCoveringMap K hK).isLocalHomeomorph
  let := coveringChartedSpace (H := H) hp
  let := covering_isManifold hp I
  intro p e he g z w
  let τ := A.reductionDeck K hK g
  have hproj := covering_projection_isLocalDiffeomorph hp I
  apply (hproj.mfderivToContinuousLinearEquiv (by simp) (τ z)).injective
  change mfderiv I I p (τ z) (mfderiv I I τ z (e z w)) =
    mfderiv I I p (τ z) (e (τ z) ((g : E ≃ₗᵢ[ℝ] E) w))
  have hc := mfderiv_comp_apply (I := I) (I' := I) (I'' := I)
    (g := p) (f := (τ : _ → _)) (x := z)
    (hproj.contMDiff.mdifferentiable (by simp) (τ z))
    (τ.contMDiff.mdifferentiable (by simp) z) (e z w)
  have hcomp : p ∘ τ = p := rfl
  rw [hcomp, he] at hc
  rw [← hc, he, A.reductionCoframe_deck]
  change (A.reductionCoframe K hK z.1 z.2).symm w =
    ((A.reductionCoframe K hK z.1 z.2).trans (g : E ≃ₗᵢ[ℝ] E)).symm
      ((g : E ≃ₗᵢ[ℝ] E) w)
  simp only [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]

end FiberBundle.SmoothCoframeAtlas
