/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.FiniteLieCoframeCover
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionInfranil
import RicciFlow.Geometry.Metric.AlmostFlatBounds

/-! # The Gromov--Ruh almost flat classification

Dimension alone chooses a positive curvature-diameter threshold and a finite
holonomy bound before the manifold and metric. The actual curvature hypothesis
constructs the normalized finite cover, equivariant weak coframe, nilpotent
cover and affine quotient in sequence. The conclusion concerns the original
smooth structure and an ordinary simply connected nilpotent Lie group.
-/

noncomputable section
open Bundle Set Manifold LieGroup SemidirectProduct
open scoped Manifold ContDiff
namespace DifferentialGeometry.SmoothRiemannianMetric
open Geometry.Riemannian
universe v u
section MetricFiberInstances
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Gromov--Ruh: dimensional constants classify every closed connected
almost-flat manifold as an infranilmanifold, with a dimensionally bounded
translation index. Both constants precede the manifold and metric, and the
presenting simply connected nilpotent Lie group has the original dimension. -/
theorem exists_gromovRuh_constants (n : ℕ) (hn : 2 ≤ n) :
    ∃ ε > 0, ∃ w : ℕ, 1 ≤ w ∧
      ∀ (H : Type v) [TopologicalSpace H]
        (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) [I.Boundaryless]
        (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [CompactSpace M] [ConnectedSpace M]
        (g : SmoothRiemannianMetric I M), g.AlmostFlatBound ε →
        ∃ N : SimplyConnectedNilpotentGroup.{0},
          Module.finrank ℝ N.Model = n ∧
            ∃ S : InfranilPresentation N.model N.Group I M,
              (translationKernel S.affineGroup).index ≤ w := by
  let δ := min (1 / 4096 : ℝ) (InnerProductSpace.operatorExpRadius n / 64)
  have hδ : 0 < δ := lt_min (by norm_num)
    (div_pos (InnerProductSpace.operatorExpRadius_pos n) (by norm_num))
  obtain ⟨ε, hε, hcover⟩ := exists_uniform_finite_lie_coframe_cover n hn hδ
  refine ⟨ε, hε, LinearIsometryEquiv.nestedApproximationCount n (3 / 4000),
    LinearIsometryEquiv.nestedApproximationCount_pos n (3 / 4000), ?_⟩
  intro H instH I instIB M instM instChart instMan instT2 instComp instConn g hflat
  obtain ⟨K, hK, D, hD, hsec, hdist, hsmall⟩ := hflat.exists_pos_bounds
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff, (isMetricNorm_of_riemannianBundle g).inner_eq⟩
  obtain ⟨J, hJ, hcard, A, htrans, z₀, _, _, hscale, hquant⟩ :=
    hcover H I M g hK hsec hD hdist hsmall
  let _ := hJ
  obtain ⟨N, hdim, S, hindex⟩ :=
    A.exists_infranilPresentation_of_quantitative_component J htrans
      (EuclideanSpace.basisFun (Fin n) ℝ) z₀ g
      (4 * (LinearIsometryEquiv.nestedApproximationCount n (3 / 4000) : ℝ) * D)
      hscale (by simpa only [Fintype.card_fin] using hquant)
  exact ⟨N, by simpa only [Fintype.card_fin] using hdim, S, hindex.trans hcard.le⟩

end MetricFiberInstances
end DifferentialGeometry.SmoothRiemannianMetric
