/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.SelectedPointedSequence
import RicciFlow.Geometry.Curvature.Metric.NormConversion
import RicciFlow.Geometry.Flow.RicciFlow.Interval

/-! # Actual selected geometric inputs for the kernel-limit consumer -/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal
universe u
namespace RicciFlow.Pseudolocality.Contradiction

/-- The actual selected rescaled family solves Ricci flow on the closed quarter
window used by its pointed limit, with the original terminal time retained. -/
theorem SelectedCounterexample.rescaled_quarter_isSolutionOn
    {n : ℕ} {a δ e α A : ℝ} {c : CompleteCounterexample.{u} n a δ e}
    (s : SelectedCounterexample c α A) (hα : 0 < α) :
    IsSolutionOn ({ base.metric := rescaledMetricFamily c.g s.Q s.Q_pos s.time } :
      SolutionOn (I := 𝓡 n) (M := c.M)
        (RealTimeInterval.closed (-(α / 4)) 0 (by linarith))) := by
  have hs := (s.rescaled_cylinder hα).1
  have hsub : Icc (-(α / 4)) 0 ⊆ Icc (-α / 2) 0 := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  exact (hs.mono hsub).isSolutionOn (uniqueDiffOn_Icc (by linarith))

/-- The original selected curvature cylinder supplies a common base scalar
bound; no global bound uniform over the source manifolds is needed. -/
theorem SelectedCounterexample.rescaled_base_scalar_le
    {n : ℕ} {a δ e α A : ℝ} {c : CompleteCounterexample.{u} n a δ e}
    (s : SelectedCounterexample c α A) (hα : 0 < α)
    {t : ℝ} (ht : t ∈ Icc (-α / 2) 0) :
    metricScalarAt (rescaledMetricFamily c.g s.Q s.Q_pos s.time t) s.point ≤
      (n : ℝ) ^ 2 * 4 := by
  let g := rescaledMetricFamily c.g s.Q s.Q_pos s.time
  have hp : s.point ∈ riemannianClosedBallOf (g 0) s.point (A / 10) := by
    change riemannianEDistOf (g 0) s.point s.point ≤ ENNReal.ofReal (A / 10)
    rw [riemannianEDistOf_self]
    exact zero_le
  have hb := (s.rescaled_cylinder hα).2.2.2.2 s.point hp t ht
  have hscalar := scalar_abs_le_rm (g t) s.point
  change |metricScalarAt (g t) s.point| ≤ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) ^ 2 *
    curvatureNorm (g t) s.point at hscalar
  simp only [finrank_euclideanSpace_fin] at hscalar
  exact (le_abs_self _).trans (hscalar.trans
    (mul_le_mul_of_nonneg_left hb (sq_nonneg (n : ℝ))))

end RicciFlow.Pseudolocality.Contradiction
