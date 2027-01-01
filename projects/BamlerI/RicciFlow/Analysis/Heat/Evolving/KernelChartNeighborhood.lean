/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelObservationBoxGeometry

/-! # Neighborhoods represented by core chart balls -/
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- A positive coordinate ball centered at a core point represents a neighborhood
of the same original manifold point. -/
theorem core_chart_ball_image_mem_nhds (U : TopologicalSpace.Opens M) (p : U)
    {r : ℝ} (hr : 0 < r) :
    (fun z => ((extChartAt I p).symm ((toEuclidean (E := E)).symm z)).val) ''
      closedBall (toEuclidean (E := E) (extChartAt I p p)) r ∈ 𝓝 (p : M) := by
  have hc : ContinuousAt (fun q : U => toEuclidean (E := E) (extChartAt I p q)) p :=
    (toEuclidean (E := E)).continuous.continuousAt.comp (continuousAt_extChartAt p)
  have hs : (extChartAt I p).source ∈ 𝓝 p :=
    (isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p)
  have hn := inter_mem hs (hc.preimage_mem_nhds (closedBall_mem_nhds _ hr))
  have hi := U.isOpen.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hn
  apply mem_of_superset hi
  rintro x ⟨q, ⟨hq, hb⟩, rfl⟩
  refine ⟨toEuclidean (E := E) (extChartAt I p q), hb, ?_⟩
  simp only [ContinuousLinearEquiv.symm_apply_apply, (extChartAt I p).left_inv hq]

/-- Every core chart center admits a buffered closed coordinate ball of radius
at most one inside the actual chart target. -/
theorem exists_buffered_core_chart_ball [I.Boundaryless]
    (U : TopologicalSpace.Opens M) (p : U) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧
      closedBall (toEuclidean (E := E) (extChartAt I p p)) R ⊆
        (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target := by
  have ho := (isOpen_extChartAt_target (I := I) p).preimage
    (toEuclidean (E := E)).symm.continuous
  have hm : toEuclidean (E := E) (extChartAt I p p) ∈
      (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target := by
    simpa only [mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using
      mem_extChartAt_target p
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hm)
  refine ⟨min (ε / 2) 1, lt_min (by linarith) zero_lt_one, min_le_right _ _, ?_⟩
  exact (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (by linarith))).trans hsub

end RicciFlow.Analysis.Heat.Evolving
