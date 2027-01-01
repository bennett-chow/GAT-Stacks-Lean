import Mathlib.Analysis.Complex.Basic

/-! Exact finite power-polynomial shifts and their leading limits. -/
noncomputable section
open Filter
open scoped Topology
namespace Polynomial

/-- Splitting off the constant term in a finite power polynomial. -/
theorem sum_range_pow_mul_shift (A : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    (∑ k ∈ Finset.range (n + 1), t ^ k * A k) =
      A 0 + t * ∑ k ∈ Finset.range n, t ^ k * A (k + 1) := by
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul]
  rw [add_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [pow_succ]
  ring

/-- A finite power polynomial tends to its original constant coefficient at zero from the right. -/
theorem tendsto_sum_range_pow_mul (A : ℕ → ℝ) (n : ℕ) :
    Tendsto (fun t : ℝ => ∑ k ∈ Finset.range (n + 1), t ^ k * A k)
      (𝓝[>] 0) (𝓝 (A 0)) := by
  have hc : Continuous (fun t : ℝ => ∑ k ∈ Finset.range (n + 1), t ^ k * A k) := by
    fun_prop
  simpa [Finset.sum_range_succ'] using (hc.continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

end Polynomial
