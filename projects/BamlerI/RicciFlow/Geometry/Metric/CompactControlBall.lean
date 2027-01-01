/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.CompleteMetricExists
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! # Compact control balls on possibly incomplete manifolds

An auxiliary complete metric supplies a compact ball containing a prescribed
compact set. No completeness of the given metric is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped ContDiff Topology
namespace DifferentialGeometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- A compact control set lies in a buffered compact ball for some complete
smooth auxiliary metric, regardless of completeness of the initial metric. -/
theorem exists_complete_metric_compact_control_ball
    (R : SmoothRiemannianMetric I M) (O : M) {K : Set M} (hK : IsCompact K) :
    ∃ (A : SmoothRiemannianMetric I M) (r : ℝ), RiemannianMetricComplete A ∧
      1 ≤ r ∧ K ⊆ riemannianBallOf A O r ∧
      IsCompact (riemannianClosedBallOf A O (r+1)) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  obtain ⟨A, _, hA, _, _, _, _⟩ := exists_riemannianMetricComplete_eqOn_of_isCompact R hK
  let : PseudoMetricSpace M := A.toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  obtain ⟨s, hs⟩ := (Metric.isBounded_iff_subset_ball O).mp hK.isBounded
  let r := max 1 s
  refine ⟨A, r, hA, le_max_left _ _, ?_, hA.closedEBall_isCompact O (r+1)⟩
  intro x hx
  have hd : dist O x < r := by
    have h := hs hx
    rw [Metric.mem_ball, dist_comm] at h
    exact h.trans_le (le_max_right _ _)
  change edist O x < ENNReal.ofReal r
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact hd

end DifferentialGeometry
