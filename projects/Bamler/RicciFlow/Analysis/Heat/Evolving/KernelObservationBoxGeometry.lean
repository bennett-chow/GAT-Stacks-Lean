/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelObservationBox

/-! # Closed-domain geometry of kernel observation boxes -/
noncomputable section
open Set Metric Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving.KernelObservationBox
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {a b : ℝ}

/-- The compact observation set stays inside the fixed derivative domain. -/
theorem observationSet_subset_derivativeDomain (B : KernelObservationBox I M a b) :
    B.observationSet ⊆ B.derivativeDomain := by
  intro w hw
  exact ⟨⟨hw.1.1, B.laterBall (closedBall_subset_closedBall B.laterRadius_lt.le hw.1.2)⟩,
    ⟨hw.2.1, B.earlierBall (closedBall_subset_closedBall B.earlierRadius_lt.le hw.2.2)⟩⟩

/-- Both chart cylinders form one convex observation set in the actual product norm. -/
theorem convex_observationSet (B : KernelObservationBox I M a b) :
    Convex ℝ B.observationSet :=
  ((convex_Icc _ _).prod (convex_closedBall _ _)).prod
    ((convex_Icc _ _).prod (convex_closedBall _ _))

/-- The observation set is compact in the fixed finite-dimensional coordinate space. -/
theorem isCompact_observationSet (B : KernelObservationBox I M a b) :
    IsCompact B.observationSet :=
  (isCompact_Icc.prod (isCompact_closedBall _ _)).prod
    (isCompact_Icc.prod (isCompact_closedBall _ _))

/-- All faces and corners are limits of interior points of the same observation set. -/
theorem closure_interior_observationSet (B : KernelObservationBox I M a b) :
    closure (interior B.observationSet) = B.observationSet := by
  simp only [observationSet, interior_prod_eq, closure_prod_eq, interior_Icc,
    interior_closedBall _ B.laterRadius_pos.ne', interior_closedBall _ B.earlierRadius_pos.ne',
    closure_ball _ B.laterRadius_pos.ne', closure_ball _ B.earlierRadius_pos.ne',
    closure_Ioo B.later_lt_b.ne, closure_Ioo (neg_lt_neg B.a_lt_earlier).ne]

/-- Unique differentiability holds on the closed observation set, including its corners. -/
theorem uniqueDiffOn_observationSet (B : KernelObservationBox I M a b) :
    UniqueDiffOn ℝ B.observationSet := by
  have hball (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (r : ℝ) (hr : 0 < r) :
      UniqueDiffOn ℝ (closedBall x r) :=
    uniqueDiffOn_convex (convex_closedBall x r)
      ⟨x, ball_subset_interior_closedBall (mem_ball_self hr)⟩
  exact ((uniqueDiffOn_Icc B.later_lt_b).prod
    (hball _ _ B.laterRadius_pos)).prod
      ((uniqueDiffOn_Icc (neg_lt_neg B.a_lt_earlier)).prod (hball _ _ B.earlierRadius_pos))

/-- Actual full jets are unambiguous on the original larger derivative domain. -/
theorem uniqueDiffOn_derivativeDomain [I.Boundaryless] (B : KernelObservationBox I M a b) :
    UniqueDiffOn ℝ B.derivativeDomain := by
  have hp := (isOpen_extChartAt_target (I := I) B.laterChart).preimage
    (toEuclidean (E := E)).symm.continuous
  have hq := (isOpen_extChartAt_target (I := I) B.earlierChart).preimage
    (toEuclidean (E := E)).symm.continuous
  exact ((uniqueDiffOn_Icc B.later_lt_b).prod hp.uniqueDiffOn).prod
    ((uniqueDiffOn_Icc (neg_lt_neg B.a_lt_earlier)).prod hq.uniqueDiffOn)

/-- The actual point map sends every observation point into the original
positive-time-gap domain, including the original earliest and final times. -/
theorem pointMap_mem_kernelDomain (B : KernelObservationBox I M a b)
    {w : (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hw : w ∈ B.observationSet) : B.pointMap w ∈ kernelDomain M a b := by
  have hgap : B.earlier < B.later :=
    B.earlier_lt_buffer.trans (B.buffers_separated.trans B.buffer_lt_later)
  change a ≤ -w.2.1 ∧ -w.2.1 < w.1.1 ∧ w.1.1 ≤ b
  exact ⟨by linarith [hw.2.1.2], by linarith [hw.2.1.1, hw.1.1.1], hw.1.1.2⟩

end RicciFlow.Analysis.Heat.Evolving.KernelObservationBox
