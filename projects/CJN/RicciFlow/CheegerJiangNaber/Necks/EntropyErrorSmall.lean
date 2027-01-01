/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.SmoothEntropyBudget

/-! Choose the comparison tolerance before the neck tolerance. -/

noncomputable section
open Filter Metric
open scoped Topology
namespace CheegerJiangNaber

/-- For a prescribed positive error, choose the entropy-volume accuracy first,
then a positive neck threshold. The statement leaves any additional analytic
threshold to be imposed by taking a smaller minimum. -/
theorem exists_neckEntropyComparisonError_le (n : ℕ) (v : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ → neckEntropyComparisonError n v δ ε ≤ τ := by
  let ε := τ / 4
  have hcont : Continuous (fun δ : ℝ => neckEntropyComparisonError n v δ ε) := by
    unfold neckEntropyComparisonError
    fun_prop
  have hzero : neckEntropyComparisonError n v 0 ε < τ := by
    simp only [neckEntropyComparisonError, mul_zero, zero_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      zero_div, add_zero, ε]
    linarith
  have hevent : ∀ᶠ δ in 𝓝 (0 : ℝ), neckEntropyComparisonError n v δ ε < τ :=
    hcont.continuousAt.eventually_lt continuousAt_const hzero
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hevent
  refine ⟨ε, by dsimp only [ε]; positivity,
    min (r / 2) (1 / 4), lt_min (by positivity) (by norm_num), min_le_right _ _, ?_⟩
  intro δ hδ hδ₀
  apply le_of_lt
  apply hball
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hδ]
  have hh := hδ₀.trans (min_le_left (r / 2) (1 / 4))
  linarith only [hh, hr]

end CheegerJiangNaber
