/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Family.ChartHeatRegularity
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-!
# Joint smoothness of the Laplacian in a smooth metric family

Both the metric and scalar function may vary with time. The proof differentiates
the actual Voss–Weyl flux in a fixed chart and divides by its positive canonical
volume density. It makes no assertion of smoothness at a time boundary.
-/

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Manifold Topology

namespace RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The canonical spatial Laplacian is jointly smooth when the metric and the
scalar function are jointly smooth on an open regular-time slab. -/
theorem contMDiffOn_laplacian_of_metricFamilySmoothOn
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) {J : Set ℝ} (hJ : IsOpen J)
    (hJreg : J ⊆ D.regular) {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (J ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => laplacian (Geometry.Connection.LeviCivita (g p.1))
        (g p.1) (u p.1) p.2) (J ×ˢ univ) := by
  classical
  have hus (t : ℝ) (ht : t ∈ J) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := by
    intro x
    exact (hu.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).curry_right
  intro p hp
  let a := p.2
  let F : ℝ × E → ℝ := fun q =>
    (∑ i, partialDeriv i (chartVossWeylIntegrand (g q.1) a (u q.1) i) q.2) /
      chartDensityOnE (g q.1) a q.2
  have hF : ContDiffOn ℝ ∞ F (J ×ˢ interior (extChartAt I a).target) := by
    apply ContDiffOn.div
    · apply ContDiffOn.sum
      intro i _
      have hi := chartVossWeylIntegrand_contDiffOn_of_metricFamilySmoothOn
        hg hJreg hJ.uniqueDiffOn hu a i
      exact ((DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
        (G := fun t y => chartVossWeylIntegrand (g t) a (u t) i y)
        hJ.uniqueDiffOn isOpen_interior hi).clm_apply
          (contDiffOn_const (c := chartModelBasis E i))).congr (fun _ _ => rfl)
    · exact hg.chartDensityOnE_contDiffOn hJreg a
    · intro q hq
      exact (chartDensity_pos (g q.1) a
        (extChartAt_symm_mem_trivializationAt_baseSet (I := I) a
          (interior_subset hq.2))).ne'
  have htarg : extChartAt I a p.2 ∈ interior (extChartAt I a).target := by
    rw [(isOpen_extChartAt_target (I := I) a).interior_eq]
    exact mem_extChartAt_target p.2
  have hc : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞
      (fun q : ℝ × M => (q.1, extChartAt I a q.2)) p :=
    contMDiffAt_fst.prodMk_space (contMDiffAt_extChartAt.comp p contMDiffAt_snd)
  have hcomp := ((hF.contDiffAt ((hJ.prod isOpen_interior).mem_nhds
    ⟨hp.1, htarg⟩)).contMDiffAt.comp p hc)
  apply (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(hJ.prod isOpen_univ).mem_nhds hp,
      continuousAt_snd.tendsto.eventually (extChartAt_source_mem_nhds (I := I) a)]
    with q hq hsrc
  dsimp only [Function.comp_def]
  rw [laplacian_levi_eq (g q.1) (hus q.1 hq.1),
    voss_weyl_laplacian_formula_pointwise (g q.1) a (hus q.1 hq.1)
      (by rwa [extChartAt_source (I := I) a] at hsrc)]
  dsimp only [F, chartVossWeylLaplacian, chartDensityOnE]
  rw [(extChartAt I a).left_inv hsrc]

end RicciFlow.Geometry.Operator
