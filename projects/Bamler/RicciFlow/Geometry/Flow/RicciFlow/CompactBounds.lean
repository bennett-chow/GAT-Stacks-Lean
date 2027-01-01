/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.CurvatureContinuity

/-!
# Uniform curvature bound from compact spacetime

A smooth Ricci flow on a compact manifold has one bound on its full curvature
norm over a compact time interval, including both endpoints. No uniform bound on
a family of different flows is asserted.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Flow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- A single flow-specific bound over the whole compact spacetime slab. -/
theorem IsRicciFlowOn.exists_uniform_curvature_bound_of_compact
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hg : IsRicciFlowOn g (Icc a b)) (hab : a < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : M,
      Real.sqrt (normSq0S (g t) x 4 (metricRm04At (g t) x)) ≤ C := by
  let D := RealTimeInterval.closed a b hab.le
  have hS := hg.isSolutionOn (D := D) (uniqueDiffOn_Icc hab)
  have hc : ContinuousOn (fun p : ℝ × M =>
      Real.sqrt (normSq0S (g p.1) p.2 4 (metricRm04At (g p.1) p.2)))
      (Icc a b ×ˢ (univ : Set M)) := by
    simpa only [D, RealTimeInterval.closed, DifferentialGeometry.PDE.RicciFlow.SolutionFamily.rm04,
      metricRm04_apply] using hS.continuousOn_riemannNorm
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod
    (isCompact_univ : IsCompact (univ : Set M))).exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, fun t ht x => ?_⟩
  have hx := hC (t, x) ⟨ht, mem_univ x⟩
  rw [Real.norm_eq_abs] at hx
  exact (le_abs_self _).trans (hx.trans (le_max_left C 0))

end RicciFlow.Geometry.Flow
