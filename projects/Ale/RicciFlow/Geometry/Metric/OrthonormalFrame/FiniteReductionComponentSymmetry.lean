/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionComponentFrame
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionDeckComponent
import RicciFlow.Topology.Manifold.CoveringDeck
import DifferentialGeometry.Geometry.Metric.CoveringPullback

/-! # Actual constant orthogonal deck symmetry on the connected cover

The original component stabilizer acts by actual diffeomorphisms of the
connected cover. Its pulled-back metric is invariant and its global frame
transforms by the constant row matrix of the original orthogonal element.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace FiberBundle.SmoothCoframeAtlas
open DifferentialGeometry DifferentialGeometry.Topology.Manifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
section MetricFiberInstances

-- Lean scopes instance erasure to this section.
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {ι : Type*} (A : SmoothCoframeAtlas I E (TangentSpace I : M → Type _) ι)
  (K : Subgroup (E ≃ₗᵢ[ℝ] E)) [Finite K]
  (hK : ∀ i j x, x ∈ A.domain i → x ∈ A.domain j →
    (A.coframe i x).symm.trans (A.coframe j x) ∈ K)

/-- The actual component-preserving deck element is a diffeomorphism of
the original connected finite cover with its canonical covering atlas. -/
def componentDeckDiffeomorph (z₀ : (A.reductionCore K hK).TotalSpace)
    (a : A.componentDeckSubgroup K hK z₀) :
    letI := coveringChartedSpace (H := H)
      ((A.reduction_connected_component_cover K hK z₀).2.2.2.1).isLocalHomeomorph
    Diffeomorph I I (connectedComponent z₀) (connectedComponent z₀) ∞ :=
  ((A.reduction_connected_component_cover K hK z₀).2.2.2.1).isLocalHomeomorph.deckDiffeomorph I
    (A.componentDeckHomeomorph K hK z₀ a) (fun _ => rfl)

/-- The actual connected-cover parallelism has an invariant metric and a
constant row frame action, with rows given by the original orthogonal element.
The metric and projection hypotheses are the literal outputs of the actual
component parallelism producer. -/
theorem componentDeck_parallelism_symmetry
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℝ E)
    (z₀ : (A.reductionCore K hK).TotalSpace) (g : SmoothRiemannianMetric I M) :
    let p := fun z : connectedComponent z₀ => (A.reductionCore K hK).proj z
    let hp := (A.reduction_connected_component_cover K hK z₀).2.2.2.1
    letI := coveringChartedSpace (H := H) hp.isLocalHomeomorph
    letI := covering_isManifold hp.isLocalHomeomorph I
    ∀ P : SmoothOrthonormalParallelism I (connectedComponent z₀) κ,
      P.metric = localPullMetric g p
        (covering_projection_isLocalDiffeomorph hp.isLocalHomeomorph I) →
      (∀ i z, mfderiv I I p z (P.frame i z) =
        (A.reductionCoframe K hK z.1.1 z.1.2).symm (b i)) →
      ∀ a : A.componentDeckSubgroup K hK z₀,
        let τ := A.componentDeckDiffeomorph K hK z₀ a
        (∀ z v w, P.metric.inner (τ z) (mfderiv I I τ z v) (mfderiv I I τ z w) =
          P.metric.inner z v w) ∧
        ∀ i z, mfderiv I I τ z (P.frame i z) =
          ∑ j, (b.repr ((a.1 : E ≃ₗᵢ[ℝ] E) (b i))) j • P.frame j (τ z) := by
  let hp := (A.reduction_connected_component_cover K hK z₀).2.2.2.1
  let := coveringChartedSpace (H := H) hp.isLocalHomeomorph
  let := covering_isManifold hp.isLocalHomeomorph I
  intro p _ P hmetric hframe a τ
  have hloc := covering_projection_isLocalDiffeomorph hp.isLocalHomeomorph I
  constructor
  · intro z v w
    exact (congrArg (fun m : SmoothRiemannianMetric I (connectedComponent z₀) =>
      m.inner (τ z) (mfderiv I I τ z v) (mfderiv I I τ z w)) hmetric).trans
        ((Geometry.Riemannian.localPullMetric_deck_isometry g p hloc τ
          (fun _ => rfl) z v w).trans
          (congrArg (fun m : SmoothRiemannianMetric I (connectedComponent z₀) =>
            m.inner z v w) hmetric).symm)
  · intro i z
    apply (hloc.mfderivToContinuousLinearEquiv (by simp) (τ z)).injective
    change mfderiv I I p (τ z) (mfderiv I I τ z (P.frame i z)) =
      mfderiv I I p (τ z) (∑ j,
        (b.repr ((a.1 : E ≃ₗᵢ[ℝ] E) (b i))) j • P.frame j (τ z))
    have hc := mfderiv_comp_apply (I := I) (I' := I) (I'' := I)
      (g := p) (f := (τ : _ → _)) (x := z)
      (hloc.contMDiff.mdifferentiable (by simp) (τ z))
      (τ.contMDiff.mdifferentiable (by simp) z) (P.frame i z)
    change mfderiv I I p z (P.frame i z) =
      mfderiv I I p (τ z) (mfderiv I I τ z (P.frame i z)) at hc
    have hs : mfderiv I I p (τ z) (∑ j,
        (b.repr ((a.1 : E ≃ₗᵢ[ℝ] E) (b i))) j • P.frame j (τ z)) =
        (A.reductionCoframe K hK (τ z).1.1 (τ z).1.2).symm
          ((a.1 : E ≃ₗᵢ[ℝ] E) (b i)) := by
      calc
        _ = ∑ j, (b.repr ((a.1 : E ≃ₗᵢ[ℝ] E) (b i))) j •
            mfderiv I I p (τ z) (P.frame j (τ z)) := by
          simp only [map_sum, map_smul]
        _ = ∑ j, (b.repr ((a.1 : E ≃ₗᵢ[ℝ] E) (b i))) j •
            (A.reductionCoframe K hK (τ z).1.1 (τ z).1.2).symm (b j) := by
          apply Finset.sum_congr rfl
          intro j _
          exact congrArg (fun v => (b.repr ((a.1 : E ≃ₗᵢ[ℝ] E) (b i))) j • v)
            (hframe j (τ z))
        _ = (A.reductionCoframe K hK (τ z).1.1 (τ z).1.2).symm
            (∑ j, (b.repr ((a.1 : E ≃ₗᵢ[ℝ] E) (b i))) j • b j) := by
          simp only [map_sum, map_smul]
        _ = _ := congrArg (A.reductionCoframe K hK (τ z).1.1 (τ z).1.2).symm
          (b.sum_repr ((a.1 : E ≃ₗᵢ[ℝ] E) (b i)))
    have hq : (A.reductionCoframe K hK (τ z).1.1 (τ z).1.2).symm
        ((a.1 : E ≃ₗᵢ[ℝ] E) (b i)) =
        (A.reductionCoframe K hK z.1.1 z.1.2).symm (b i) := by
      change ((A.reductionCoframe K hK z.1.1 z.1.2).trans
        (a.1 : E ≃ₗᵢ[ℝ] E)).symm ((a.1 : E ≃ₗᵢ[ℝ] E) (b i)) = _
      simp only [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.symm_apply_apply]
    exact hc.symm.trans ((hframe i z).trans (hq.symm.trans hs.symm))

end MetricFiberInstances

end FiberBundle.SmoothCoframeAtlas
