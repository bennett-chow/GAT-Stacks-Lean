/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Oscillation of a continuously varying bilinear form -/
open Filter
open scoped Topology
namespace RicciFlow.Analysis
variable {Y V : Type*} [TopologicalSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Operator norm variation controls every ordered pair in one spatial neighborhood. -/
theorem eventually_bilinear_variation {B : Y → V →L[ℝ] V →L[ℝ] ℝ}
    {p : Y} (h : ContinuousAt B p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 p, ∀ v w : V, |B y v w - B p v w| ≤ ε * ‖v‖ * ‖w‖ := by
  filter_upwards [h.tendsto.eventually (Metric.ball_mem_nhds (B p) hε)] with y hy
  have hnorm : ‖B y - B p‖ ≤ ε := by simpa only [Metric.mem_ball, dist_eq_norm] using hy.le
  intro v w
  exact ((B y - B p).le_opNorm₂ v w).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)) (norm_nonneg w))
end RicciFlow.Analysis
