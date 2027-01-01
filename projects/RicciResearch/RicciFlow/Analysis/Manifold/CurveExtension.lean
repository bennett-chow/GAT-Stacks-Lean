/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! A curve smooth on a neighborhood has a globally smooth representative
of the same germ, obtained by a scalar cutoff reparametrization. -/

noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Local smoothness near a real parameter suffices to extend a curve's germ
to a globally smooth curve. No target-space linear structure is needed. -/
theorem exists_contMDiff_curve_eventuallyEq (γ : ℝ → M) {U : Set ℝ} {ε : ℝ}
    (hU : U ∈ 𝓝 ε) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ U) :
    ∃ Γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ Γ ∧ Γ =ᶠ[𝓝 ε] γ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  let χ : ContDiffBump ε := ⟨δ / 2, δ, by positivity, by linarith⟩
  let σ (r : ℝ) := ε + χ r * (r - ε)
  have hσ : ContDiff ℝ ∞ σ :=
    contDiff_const.add (χ.contDiff.mul (contDiff_id.sub contDiff_const))
  have hσU (r : ℝ) : σ r ∈ U := by
    by_cases hr : |r - ε| < δ
    · apply hball
      change dist (ε + χ r * (r - ε)) ε < δ
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg (r - ε)) χ.le_one).trans_lt hr
    · have hz : χ r = 0 := χ.zero_of_le_dist (by
        simpa only [Real.dist_eq] using le_of_not_gt hr)
      simpa only [σ, hz, zero_mul, add_zero] using mem_of_mem_nhds hU
  have he : σ =ᶠ[𝓝 ε] id := by
    filter_upwards [Metric.ball_mem_nhds ε (half_pos hδ)] with r hr
    have hχ : χ r = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hr)
    simp only [σ, hχ, one_mul, add_sub_cancel, id_eq]
  refine ⟨γ ∘ σ, hγ.comp_contMDiff hσ.contMDiff hσU, ?_⟩
  filter_upwards [he] with r hr
  exact congrArg γ hr

end RicciFlow.Analysis.Manifold
