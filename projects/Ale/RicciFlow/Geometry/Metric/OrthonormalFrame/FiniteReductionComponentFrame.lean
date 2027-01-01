/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionMetricFrame
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionComponent
import RicciFlow.Geometry.Connection.FrameParallelism

/-! # Actual global orthonormal parallelism on a connected finite cover

The component inclusion is proved smooth through its actual covering
projection. The original tautological frame then lifts through the actual
component projection, with its literal pullback metric and exact projection
identity. The same frame constructs a smooth parallel connection.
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

/-- The chosen connected component carries an actual full smooth
orthonormal frame for the literal component-projection pullback metric. -/
theorem exists_component_orthonormal_frame
    (z₀ : (A.reductionCore K hK).TotalSpace) (g : SmoothRiemannianMetric I M)
    (hinner : ∀ x v w, g.inner x v w = inner ℝ v w) :
    let p := fun z : connectedComponent z₀ => (A.reductionCore K hK).proj z
    let hp := (A.reduction_connected_component_cover K hK z₀).2.2.2.1
    letI := coveringChartedSpace (H := H) hp.isLocalHomeomorph
    letI := covering_isManifold hp.isLocalHomeomorph I
    ∃ e : ∀ z : connectedComponent z₀, E ≃L[ℝ] TangentSpace I z,
      (∀ w, ContMDiff I I.tangent ∞ (fun z => (⟨z, e z w⟩ : TangentBundle I _))) ∧
      (∀ z v w, (localPullMetric g p
        (covering_projection_isLocalDiffeomorph hp.isLocalHomeomorph I)).inner z
          (e z v) (e z w) = inner ℝ v w) ∧
      ∀ z w, mfderiv I I p z (e z w) =
        (A.reductionCoframe K hK z.1.1 z.1.2).symm w := by
  let hp := (A.reduction_connected_component_cover K hK z₀).2.2.2.1
  let := coveringChartedSpace (H := H) hp.isLocalHomeomorph
  let := covering_isManifold hp.isLocalHomeomorph I
  let hR := (A.reductionCore_isCoveringMap K hK).isLocalHomeomorph
  let := coveringChartedSpace (H := H) hR
  let := covering_isManifold hR I
  have hinc : ContMDiff I I ∞
      (Subtype.val : connectedComponent z₀ → (A.reductionCore K hK).TotalSpace) := by
    intro z
    apply covering_lift_contMDiffAt hR I continuous_subtype_val.continuousAt
    exact (covering_projection_contMDiff hp.isLocalHomeomorph I) z
  apply exists_orthonormal_frame_localPullMetric g
    (covering_projection_isLocalDiffeomorph hp.isLocalHomeomorph I)
    (fun z => (A.reductionCoframe K hK z.1.1 z.1.2).symm.toLinearEquiv)
  · intro w
    exact (A.contMDiff_reductionFrame K hK w).comp hinc
  · intro z v w
    rw [hinner]
    exact (A.reductionCoframe K hK z.1.1 z.1.2).symm.inner_map_map v w

/-- The same chosen connected component has a smooth actual global
orthonormal parallelism, with the original projected frame vectors. -/
theorem exists_component_parallelism
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℝ E)
    (z₀ : (A.reductionCore K hK).TotalSpace) (g : SmoothRiemannianMetric I M)
    (hinner : ∀ x v w, g.inner x v w = inner ℝ v w) :
    let p := fun z : connectedComponent z₀ => (A.reductionCore K hK).proj z
    let hp := (A.reduction_connected_component_cover K hK z₀).2.2.2.1
    letI := coveringChartedSpace (H := H) hp.isLocalHomeomorph
    letI := covering_isManifold hp.isLocalHomeomorph I
    ∃ P : SmoothOrthonormalParallelism I (connectedComponent z₀) κ,
      P.metric = localPullMetric g p
        (covering_projection_isLocalDiffeomorph hp.isLocalHomeomorph I) ∧
      (∀ i z, mfderiv I I p z (P.frame i z) =
        (A.reductionCoframe K hK z.1.1 z.1.2).symm (b i)) ∧
      CovariantDerivative.ContMDiffCovariantDerivative P.connection ∞ := by
  let hp := (A.reduction_connected_component_cover K hK z₀).2.2.2.1
  let := coveringChartedSpace (H := H) hp.isLocalHomeomorph
  let := covering_isManifold hp.isLocalHomeomorph I
  obtain ⟨e, he, ho, hproj⟩ := A.exists_component_orthonormal_frame K hK z₀ g hinner
  obtain ⟨P, hP, hframe, hD⟩ := exists_parallelism_of_linear_frame b
    (localPullMetric g (fun z : connectedComponent z₀ => (A.reductionCore K hK).proj z)
      (covering_projection_isLocalDiffeomorph hp.isLocalHomeomorph I)) e he ho
  refine ⟨P, hP, ?_, hD⟩
  intro i z
  rw [hframe]
  exact hproj z (b i)

end MetricFiberInstances

end FiberBundle.SmoothCoframeAtlas
