/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionMetricFrame
import RicciFlow.Geometry.Connection.FrameParallelism

/-! # Global parallelism on the actual finite coframe cover

The original finite cover, its literal pullback metric, and its tautological
frame construct an actual smooth connection and global orthonormal parallel
frame. The projection identity retains the original coframe vectors.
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

/-- The actual finite coframe reduction carries a smooth orthonormal
parallelism for the literal pullback metric. Its global frame projects to the
specified original tautological frame, pointwise. -/
theorem exists_reduction_parallelism
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℝ E)
    (g : SmoothRiemannianMetric I M)
    (hinner : ∀ x v w, g.inner x v w = inner ℝ v w) :
    letI := coveringChartedSpace (H := H)
      (A.reductionCore_isCoveringMap K hK).isLocalHomeomorph
    letI := covering_isManifold (A.reductionCore_isCoveringMap K hK).isLocalHomeomorph I
    let p := (A.reductionCore K hK).proj
    let hp := covering_projection_isLocalDiffeomorph
      (A.reductionCore_isCoveringMap K hK).isLocalHomeomorph I
    ∃ P : SmoothOrthonormalParallelism I (A.reductionCore K hK).TotalSpace κ,
      P.metric = localPullMetric g p hp ∧
      (∀ i z, mfderiv I I p z (P.frame i z) =
        (A.reductionCoframe K hK z.1 z.2).symm (b i)) ∧
      CovariantDerivative.ContMDiffCovariantDerivative P.connection ∞ := by
  let hp := (A.reductionCore_isCoveringMap K hK).isLocalHomeomorph
  let := coveringChartedSpace (H := H) hp
  let := covering_isManifold hp I
  obtain ⟨e, he, ho, hproj⟩ := A.exists_reduction_orthonormal_frame K hK g hinner
  obtain ⟨P, hP, hframe, hD⟩ := exists_parallelism_of_linear_frame b
    (localPullMetric g (A.reductionCore K hK).proj
      (covering_projection_isLocalDiffeomorph hp I)) e he ho
  refine ⟨P, hP, ?_, hD⟩
  intro i z
  rw [hframe]
  exact hproj z (b i)

end MetricFiberInstances

end FiberBundle.SmoothCoframeAtlas
