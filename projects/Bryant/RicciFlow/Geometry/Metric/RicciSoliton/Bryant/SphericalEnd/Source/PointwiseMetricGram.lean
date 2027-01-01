/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
import DifferentialGeometry.Geometry.Metric.RicciSoliton.HamiltonNormalizationLimit

/-! # Pointwise inverse-metric continuity from genuine tensor convergence -/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace BryantBlueprint.SphericalEnd

/-- A zeroth-order intrinsic tensor error tending to zero at a point gives
the true inverse metric in a fixed coordinate frame at that point. -/
theorem tendsto_chartInvGramMatrix_of_metricDerivNorm {E H M α : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {l : Filter α}
    (g : α → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M) (p x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (h : Tendsto (fun n => metricDerivNorm 0 (g n) g₀ g₀ x) l (𝓝 0)) :
    Tendsto (fun n => chartInvGramMatrix (g n) p x) l (𝓝 (chartInvGramMatrix g₀ p x)) := by
  have hB (v w : TangentSpace I x) :
      Tendsto (fun n => (g n).inner x v w) l (𝓝 (g₀.inner x v w)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hb (n : α) := metricDifference_abs_le (g n) g₀ g₀ x v w
    simp only [Real.dist_eq]
    apply squeeze_zero (fun _ => abs_nonneg _) hb
    simpa only [zero_mul] using (h.mul_const (Real.sqrt (g₀.inner x v v))).mul_const
      (Real.sqrt (g₀.inner x w w))
  have hG : Tendsto (fun n => chartGramMatrix (g n) p x) l (𝓝 (chartGramMatrix g₀ p x)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hB _ _
  have hd := (chartGramMatrix_det_pos g₀ p hx).ne'
  have hi : ContinuousAt Ring.inverse (chartGramMatrix g₀ p x).det := by
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hd
  exact (continuousAt_matrix_inv _ hi).tendsto.comp hG

end BryantBlueprint.SphericalEnd
