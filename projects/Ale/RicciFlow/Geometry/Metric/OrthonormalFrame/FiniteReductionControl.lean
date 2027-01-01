/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionControlledParallelism

/-! # A typed control contract for the canonical connected coframe cover

This transparent proposition retains the actual canonical component, covering
atlas, projection, pullback metric, parallelism, frame relation, curvature,
full ordered torsion, diameter scale and original orthogonal deck action.
It is a reusable conclusion contract; it assumes no existence of the frame.
-/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace FiberBundle.SmoothCoframeAtlas
open DifferentialGeometry DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature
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

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

variable [I.Boundaryless]

/-- The canonical connected component admits one actual smooth orthonormal
parallelism with its literal pullback metric, projected frame, flat connection,
diameter at most `B`, full ordered torsion times `B` less than `ε`, and the
constant original orthogonal deck action. All witnesses remain in this
transparent existential proposition. -/
def HasControlledComponentParallelism
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℝ E)
    (z₀ : (A.reductionCore K hK).TotalSpace) (g : SmoothRiemannianMetric I M)
    (B ε : ℝ) : Prop :=
    let p := fun z : connectedComponent z₀ => (A.reductionCore K hK).proj z
    let hp := (A.reduction_connected_component_cover K hK z₀).2.2.2.1
    letI := coveringChartedSpace (H := H) hp.isLocalHomeomorph
    letI := covering_isManifold hp.isLocalHomeomorph I
    ∃ P : SmoothOrthonormalParallelism I (connectedComponent z₀) κ,
      ∃ hP : CovariantDerivative.ContMDiffCovariantDerivative P.connection ∞,
        P.metric = localPullMetric g p
          (covering_projection_isLocalDiffeomorph hp.isLocalHomeomorph I) ∧
        (∀ i z, mfderiv I I p z (P.frame i z) =
          (A.reductionCoframe K hK z.1.1 z.1.2).symm (b i)) ∧
        (letI := hP; ∀ z, riemannOp P.connection z = 0) ∧
        (∀ x y, riemannianEDistOf P.metric x y ≤
          ENNReal.ofReal B) ∧
        (∀ z, Real.sqrt (∑ i, ∑ j, P.metric.inner z
          (P.connection.torsion z (P.frame i z) (P.frame j z))
          (P.connection.torsion z (P.frame i z) (P.frame j z))) * B < ε) ∧
        ∀ a : A.componentDeckSubgroup K hK z₀,
          let τ := A.componentDeckDiffeomorph K hK z₀ a
          (∀ z v w, P.metric.inner (τ z) (mfderiv I I τ z v) (mfderiv I I τ z w) =
            P.metric.inner z v w) ∧
          ∀ i z, mfderiv I I τ z (P.frame i z) =
            ∑ j, (b.repr ((a.1 : E ≃ₗᵢ[ℝ] E) (b i))) j • P.frame j (τ z)

end MetricFiberInstances
end FiberBundle.SmoothCoframeAtlas
