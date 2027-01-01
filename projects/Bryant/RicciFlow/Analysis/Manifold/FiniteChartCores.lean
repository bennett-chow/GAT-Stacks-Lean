/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetObservation
import DifferentialGeometry.Topology.Manifold.FiniteChartBalls

/-!
# Actual finite nested preferred-chart cores

The small interiors cover the compact manifold. Their closed cores lie inside
larger core interiors, and both retain the exact same preferred chart center.
The construction uses actual chart balls, including on a disconnected manifold.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped Topology Manifold
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]

/-- Actual nested compact cores in finitely many preferred charts, with the
small interiors covering the whole manifold and room to differentiate around
each small closed core. No coordinate derivative is taken on a closed set. -/
theorem exists_nested_preferred_chart_cores :
    ∃ t : Finset M, ∃ K L : {i // i ∈ t} → CompactPreferredChartCore I M,
      (∀ i, (K i).center = i.val ∧ (L i).center = i.val ∧
        (K i).carrier ⊆ interior (L i).carrier) ∧
      ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' interior (K i).carrier := by
  classical
  obtain ⟨r, hr, t, ht⟩ := DifferentialGeometry.Topology.exists_finite_extChartAt_ball_cover
    (I := I) (M := M) (a := 4) (by norm_num)
  let K (i : {i // i ∈ t}) : CompactPreferredChartCore I M :=
    { center := i.val
      carrier := Metric.closedBall (extChartAt I i.val i.val) (r i.val)
      isCompact := isCompact_closedBall _ _
      subset_target := (Metric.closedBall_subset_closedBall (by linarith [(hr i.val).1])).trans
        (hr i.val).2 }
  let L (i : {i // i ∈ t}) : CompactPreferredChartCore I M :=
    { center := i.val
      carrier := Metric.closedBall (extChartAt I i.val i.val) (2 * r i.val)
      isCompact := isCompact_closedBall _ _
      subset_target := (Metric.closedBall_subset_closedBall (by linarith [(hr i.val).1])).trans
        (hr i.val).2 }
  refine ⟨t, K, L, ?_, ?_⟩
  · intro i
    refine ⟨rfl, rfl, ?_⟩
    exact (Metric.closedBall_subset_ball (by linarith [(hr i.val).1])).trans
      Metric.ball_subset_interior_closedBall
  · intro y
    obtain ⟨i, hi, hy, hyc⟩ := ht y
    exact ⟨⟨i, hi⟩, extChartAt I i y, Metric.ball_subset_interior_closedBall hyc,
      (extChartAt I i).left_inv hy⟩

end ChartedSpace
