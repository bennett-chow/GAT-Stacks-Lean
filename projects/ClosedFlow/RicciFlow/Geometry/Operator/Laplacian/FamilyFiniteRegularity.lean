/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Regularity
import RicciFlow.Geometry.Operator.Laplacian.FiniteRegularity
import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator

/-! # Joint Laplacian continuity from actual finite spatial jets

The canonical Levi-Civita Laplacian is expressed in actual chart first and
second derivatives with the actual smooth metric coefficients. This works
within a time set, including a nondegenerate closed time interval.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

theorem SpatialC2On.laplacian_continuousOn
    {u : ℝ → M → ℝ} {J : Set ℝ} (hu : SpatialC2On (I := I) u J)
    (g : ℝ → SmoothRiemannianMetric I M) (hJ : UniqueDiffOn ℝ J)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × M => laplacian (LeviCivita (g p.1)) (g p.1) (u p.1) p.2)
      (J ×ˢ univ) := by
  have hlocal (α : M) : ContinuousOn
      (fun p : ℝ × M => laplacian (LeviCivita (g p.1)) (g p.1) (u p.1) p.2)
      (J ×ˢ (chartAt H α).source) := by
    have hmove : ContinuousOn (fun p : ℝ × M => (p.1, extChartAt I α p.2))
        (J ×ˢ (chartAt H α).source) :=
      continuousOn_fst.prodMk ((continuousOn_extChartAt (I := I) α).comp
        continuousOn_snd (fun _ hp => by simpa only [extChartAt_source] using hp.2))
    have hmaps : MapsTo (fun p : ℝ × M => (p.1, extChartAt I α p.2))
        (J ×ˢ (chartAt H α).source) (J ×ˢ interior (extChartAt I α).target) := by
      intro p hp
      refine ⟨hp.1, extChartAt_target_subset_interior_of_boundaryless α ?_⟩
      exact (extChartAt I α).map_source (by simpa only [extChartAt_source] using hp.2)
    have hInv (i j : Fin (Module.finrank ℝ E)) : ContinuousOn
        (fun p : ℝ × M => chartInvGramMatrix (g p.1) α p.2 i j)
        (J ×ˢ (chartAt H α).source) := by
      apply (((chartInvGramOnE_contDiffOn_of_contMDiffOn g hg α i j).continuousOn).comp
        hmove hmaps).congr
      intro p hp
      simp only [Function.comp_apply, chartInvGramOnE_def]
      rw [(extChartAt I α).left_inv (by simpa only [extChartAt_source] using hp.2)]
    have hΓ (i j k : Fin (Module.finrank ℝ E)) : ContinuousOn
        (fun p : ℝ × M => chartChristoffel (g p.1) α i j k (extChartAt I α p.2))
        (J ×ˢ (chartAt H α).source) := by
      have hc : ContinuousOn (fun z : ℝ × E => chartChristoffel (g z.1) α i j k z.2)
          (J ×ˢ interior (extChartAt I α).target) :=
        (chartChristoffelOnE_contDiffOn_of_contMDiffOn g hg hJ α i j k).continuousOn
      exact hc.comp (f := fun p : ℝ × M => (p.1, extChartAt I α p.2)) hmove hmaps
    have hH (i j : Fin (Module.finrank ℝ E)) : ContinuousOn
        (fun p : ℝ × M => chartHessianTensor (g p.1) α (u p.1) i j p.2)
        (J ×ˢ (chartAt H α).source) :=
      (hu.second α i j).sub (continuousOn_finsetSum Finset.univ
        (fun k _ => (hΓ i j k).mul (hu.first α k)))
    apply (continuousOn_finsetSum Finset.univ (fun i _ =>
      continuousOn_finsetSum Finset.univ (fun j _ => (hInv i j).mul (hH i j)))).congr
    intro p hp
    exact laplacian_eq_chart_hessian_trace_of_contMDiffOn_two (g p.1) α isOpen_univ
      (hu.spatial p.1 hp.1).contMDiffOn (mem_univ _) hp.2
  intro p hp
  apply (hlocal p.2 p ⟨hp.1, mem_chart_source H p.2⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((continuous_snd.isOpen_preimage _ (chartAt H p.2).open_source).mem_nhds
      (mem_chart_source H p.2))] with q hq hqc
  exact ⟨hq.1, hqc⟩
end DifferentialGeometry.Analysis.Parabolic
