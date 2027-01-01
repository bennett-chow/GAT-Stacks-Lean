/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.GromovRuh
import RicciFlow.Geometry.Metric.LowDimensionalLieCoframeCover
import RicciFlow.Geometry.LieGroup.InfranilManifold

/-! # Gromov--Ruh in every dimension and the qualitative equivalence

The zero- and one-dimensional finite torsion-free covers enter the same
classification consumer with zero bracket. The intrinsic almost-flat predicate
uses explicit sectional-curvature bounds, so no supremum over an empty set of
two-planes is involved. The independent converse then gives the equivalence.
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

/-- Closed connected manifolds of dimension zero or one have an actual
infranil presentation of the same dimension and translation index at most two.
No smallness assumption on the given metric is required. -/
theorem exists_infranilPresentation_of_dimension_le_one
    (n : ℕ) (hn : n ≤ 1) {H : Type v} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric I M) :
    ∃ N : SimplyConnectedNilpotentGroup.{0},
      Module.finrank ℝ N.Model = n ∧
        ∃ S : InfranilPresentation N.model N.Group I M,
          (translationKernel S.affineGroup).index ≤ 2 := by
  let δ := min (1 / 4096 : ℝ) (InnerProductSpace.operatorExpRadius n / 64)
  have hδ : 0 ≤ δ := le_min (by norm_num)
    (div_nonneg (InnerProductSpace.operatorExpRadius_pos n).le (by norm_num))
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff, (isMetricNorm_of_riemannianBundle g).inner_eq⟩
  obtain ⟨J, hJ, hcard, A, htrans, z₀, _, _, scale, hscale, hquant⟩ :=
    g.exists_finite_lie_coframe_cover_of_finrank_le_one
      (by simpa only [finrank_euclideanSpace_fin] using hn)
      (EuclideanSpace.basisFun (Fin n) ℝ) hδ
  let _ := hJ
  obtain ⟨N, hdim, S, hindex⟩ :=
    A.exists_infranilPresentation_of_quantitative_component J htrans
      (EuclideanSpace.basisFun (Fin n) ℝ) z₀ g scale hscale
      (by simpa only [Fintype.card_fin] using hquant)
  exact ⟨N, by simpa only [Fintype.card_fin] using hdim, S, hindex.trans hcard⟩

/-- The dimension-only Gromov--Ruh constants exist in every dimension,
including the empty two-plane cases zero and one. -/
theorem exists_gromovRuh_constants_all_dimensions (n : ℕ) :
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
  by_cases hn : 2 ≤ n
  · exact exists_gromovRuh_constants n hn
  · refine ⟨1, by norm_num, 2, by norm_num, ?_⟩
    intro H instH I instIB M instM instChart instMan instT2 instComp instConn g _
    exact exists_infranilPresentation_of_dimension_le_one n (by omega) g

/-- A closed connected smooth manifold is infranil exactly when it admits
arbitrarily almost-flat metrics. The converse uses one fixed presentation;
the forward implication applies the dimensional threshold to one metric. -/
theorem isInfranilManifold_iff_almostFlat_metrics
    (n : ℕ) {H : Type v} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] :
    IsInfranilManifold.{0} I M ↔
      ∀ ε : ℝ, 0 < ε → ∃ g : SmoothRiemannianMetric I M, g.AlmostFlatBound ε := by
  refine ⟨fun h => h.exists_almostFlat_metrics, ?_⟩
  intro h
  obtain ⟨ε, hε, _, _, hclassify⟩ := exists_gromovRuh_constants_all_dimensions n
  obtain ⟨g, hg⟩ := h ε hε
  obtain ⟨N, _, S, _⟩ := hclassify H I M g hg
  exact ⟨N, ⟨S⟩⟩

end MetricFiberInstances
end DifferentialGeometry.SmoothRiemannianMetric
