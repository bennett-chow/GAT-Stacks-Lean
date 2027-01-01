/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.SelectedPointedSequence
import RicciFlow.Pseudolocality.Compactness.InjectivityRescaledWindow
import RicciFlow.Geometry.Curvature.Metric.NormConversion
import RicciFlow.Geometry.Flow.RicciFlow.Interval

/-! # Actual injectivity-rescaled inputs for the kernel-limit consumer -/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal
universe u
namespace RicciFlow.Pseudolocality.Contradiction

/-- The actual second rescaling supplies its Ricci equation on [-1,0]
and the uniform base scalar bound from the original selected curvature cylinder.
The scaling factor is exactly the inverse square of the chosen radius. -/
theorem SelectedCounterexample.injectivity_rescaled_kernel_inputs
    {n : ℕ} {a δ e α A : ℝ} {c : CompleteCounterexample.{u} n a δ e}
    (s : SelectedCounterexample c α A) (hα : 0 < α) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hsmall : 4 * r ^ 2 ≤ α) :
    let g := rescaledMetricFamily
      (rescaledMetricFamily c.g s.Q s.Q_pos s.time) (r ^ 2)⁻¹
        (inv_pos.mpr (sq_pos_of_pos hr)) 0
    IsSolutionOn ({ base.metric := g } : SolutionOn (I := 𝓡 n) (M := c.M)
      (RealTimeInterval.closed (-1) 0 (by norm_num))) ∧
      ∀ t ∈ Icc (-1) 0, metricScalarAt (g t) s.point ≤ (n : ℝ) ^ 2 * 4 := by
  let g₀ := rescaledMetricFamily c.g s.Q s.Q_pos s.time
  let g := rescaledMetricFamily g₀ (r ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hr)) 0
  obtain ⟨hg, hcomplete, _hbounded, _hnorm, hcurv⟩ := s.rescaled_cylinder hα
  have hwindow : (1 : ℝ) * r ^ 2 ≤ α / 2 := by nlinarith [sq_nonneg r]
  have hg' : RicciFlow.Geometry.Flow.IsRicciFlowOn g₀ (Icc (-(α / 2)) 0) := by
    simpa only [neg_div] using hg
  have hc' : ∀ t ∈ Icc (-(α / 2)) 0, RiemannianMetricComplete (g₀ t) := by
    simpa only [neg_div] using hcomplete
  have hb' : ∀ x ∈ riemannianClosedBallOf (g₀ 0) s.point (A / 10),
      ∀ t ∈ Icc (-(α / 2)) 0, curvatureNorm (g₀ t) x ≤ 4 := by
    simpa only [neg_div] using hcurv
  obtain ⟨hflow, _hc, _hball, hbound, _hzero⟩ :=
    Compactness.inverse_square_rescaled_window g₀ hr hwindow s.point hg' hc' hb'
  refine ⟨hflow.isSolutionOn (uniqueDiffOn_Icc (by norm_num)), ?_⟩
  intro t ht
  have hp : s.point ∈ riemannianClosedBallOf (g 0) s.point ((A / 10) / r) := by
    change riemannianEDistOf (g 0) s.point s.point ≤ ENNReal.ofReal _
    rw [riemannianEDistOf_self]
    exact zero_le
  have hb := hbound s.point hp t ht
  have hscalar := scalar_abs_le_rm (g t) s.point
  change |metricScalarAt (g t) s.point| ≤
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) ^ 2 * curvatureNorm (g t) s.point at hscalar
  simp only [finrank_euclideanSpace_fin] at hscalar
  have hfour : curvatureNorm (g t) s.point ≤ 4 := by
    have hr2 := pow_le_pow_left₀ hr.le hr1 2
    norm_num at hr2
    nlinarith
  exact (le_abs_self _).trans (hscalar.trans
    (mul_le_mul_of_nonneg_left hfour (sq_nonneg (n : ℝ))))

end RicciFlow.Pseudolocality.Contradiction
