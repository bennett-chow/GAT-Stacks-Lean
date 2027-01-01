/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.NormalChartTube
import RicciFlow.Topology.FiberBundle.Hausdorff

/-! # One actual normal tube for a fixed complete metric and pole -/
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- A single fixed pole has an actual normal tube in the constant metric
family, even when the complete manifold is noncompact. -/
theorem exists_static_normalChartTube
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete q)
    (T : ℝ) (p : M) :
    ∃ N : NormalChartTube b (fun _ : ℝ => q) (Ioo (T - 1) (T + 1)) p,
      (T, p) ∈ N.base := by
  let : T2Space (TangentBundle I M) :=
    FiberBundle.totalSpace_t2Space (E := TangentSpace I)
  let K : ChartedSpace.CompactPreferredChartCore I M :=
    { center := p
      carrier := {(extChartAt I p) p}
      isCompact := isCompact_singleton
      subset_target := by
        intro z hz
        rw [mem_singleton_iff] at hz
        rw [hz]
        exact (extChartAt I p).map_source (mem_extChartAt_source p) }
  obtain ⟨N, hN⟩ := exists_normalChartTube_of_compact_core b (fun _ : ℝ => q)
    isOpen_univ (fun _ _ => hc) (q.contMDiff.comp contMDiff_snd).contMDiffOn K
    (a := T - 1) (c := T + 1) (subset_univ _)
  refine ⟨N, hN ⟨⟨by linarith, by linarith⟩, ?_⟩⟩
  refine ⟨(extChartAt I p) p, rfl, ?_⟩
  exact (extChartAt I p).left_inv (mem_extChartAt_source p)

end DifferentialGeometry.Geometry.Riemannian.Exponential
