/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.LowDimensionalParallelCover
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionClosedCoframe

/-! # Dimensions zero and one enter the same normalized Lie-coframe pathway

The actual finite normal cover has degree at most two. Its original torsion-free
parallelism supplies a normalized equivariant weak Lie coframe, with zero
bracket allowed. No curvature, scalar inequality, or positive-diameter
assumption is imposed, including for the zero-dimensional case.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.SmoothRiemannianMetric
open Geometry.Riemannian DifferentialGeometry.Topology.Manifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
section MetricFiberInstances
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The canonical connected finite cover in dimensions zero and one has
the same quantitative equivariant coframe contract as the higher-dimensional
almost-flat construction, for any nonnegative requested bracket bound. -/
theorem exists_finite_lie_coframe_cover_of_finrank_le_one
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E ≤ 1)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℝ E)
    {ε : ℝ} (hε : 0 ≤ ε) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
      ⟨g.inner, g.contMDiff, (isMetricNorm_of_riemannianBundle g).inner_eq⟩
    ∃ J : Subgroup (E ≃ₗᵢ[ℝ] E), ∃ hJ : Finite J,
      letI := hJ
      Nat.card J ≤ 2 ∧
    ∃ S : FiberBundle.SmoothCoframeAtlas I E (TangentSpace I) M,
    ∃ htrans : ∀ i j x, x ∈ S.domain i → x ∈ S.domain j →
      (S.coframe i x).symm.trans (S.coframe j x) ∈ J,
    ∃ z₀ : (S.reductionCore J htrans).TotalSpace,
      ConnectedSpace (connectedComponent z₀) ∧ CompactSpace (connectedComponent z₀) ∧
      ∃ B : ℝ, ∃ hB : 0 < B,
        S.HasQuantitativeLieComponentParallelism J htrans b z₀ g B hB ε := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff, (isMetricNorm_of_riemannianBundle g).inner_eq⟩
  obtain ⟨J, hJ, hcard, S, htrans, z₀, hconn, hcomp, htf⟩ :=
    g.exists_finite_torsionFree_parallel_cover_of_finrank_le_one hdim b
  let _ := hJ
  exact ⟨J, hJ, hcard, S, htrans, z₀, hconn, hcomp,
    S.exists_quantitativeLieComponentParallelism_of_torsionFree J htrans b z₀ g htf hε⟩

end MetricFiberInstances
end DifferentialGeometry.SmoothRiemannianMetric
