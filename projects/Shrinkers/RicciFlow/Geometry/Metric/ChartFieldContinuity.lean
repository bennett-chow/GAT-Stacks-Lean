/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Laplacian.VossWeylFormula
import Mathlib.Topology.Instances.Matrix

/-! # Continuity of actual inverse metric and volume density from Gram fields -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Metric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor.Coordinates
variable {X E H M : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Continuity of the actual Gram components gives continuity of the inverse
components on the same parameter set, wherever the coordinates lie in the true
chart target. -/
theorem continuousOn_chartInvGram_of_gram
    (g : X → SmoothRiemannianMetric I M) (α : M) (y : X → E) {K : Set X}
    (hy : ∀ x ∈ K, y x ∈ (extChartAt I α).target)
    (hgram : ∀ i j, ContinuousOn (fun x => chartGramOnE (g x) α i j (y x)) K)
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun x => chartInvGramOnE (g x) α i j (y x)) K := by
  classical
  let A (x : X) : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    Matrix.of (fun i j => chartGramOnE (g x) α i j (y x))
  have hA : ContinuousOn A K := continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (hgram i))
  intro x hx
  have hbase : (extChartAt I α).symm (y x) ∈
      (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]
    simpa only [extChartAt_source] using (extChartAt I α).map_target (hy x hx)
  have hdet : (A x).det ≠ 0 := (chartGramMatrix_det_pos (g x) α hbase).ne'
  have hi : ContinuousAt (fun B : Matrix (Fin (Module.finrank ℝ E))
      (Fin (Module.finrank ℝ E)) ℝ => B⁻¹) (A x) :=
    continuousAt_matrix_inv (A x) (by
      simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet)
  exact ((continuous_apply j).comp (continuous_apply i)).continuousAt.comp_continuousWithinAt
    (hi.comp_continuousWithinAt (hA x hx))

/-- The actual coordinate volume density is continuous wherever the Gram
components are continuous. No inverse or positivity assumption is needed here. -/
theorem continuousOn_chartDensity_of_gram
    (g : X → SmoothRiemannianMetric I M) (α : M) (y : X → E) {K : Set X}
    (hgram : ∀ i j, ContinuousOn (fun x => chartGramOnE (g x) α i j (y x)) K) :
    ContinuousOn (fun x => chartDensityOnE (g x) α (y x)) K := by
  let A (x : X) : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    Matrix.of (fun i j => chartGramOnE (g x) α i j (y x))
  have hA : ContinuousOn A K := continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (hgram i))
  exact (Real.continuous_sqrt.comp continuous_id.matrix_det).comp_continuousOn hA

end RicciFlow.Geometry.Metric
