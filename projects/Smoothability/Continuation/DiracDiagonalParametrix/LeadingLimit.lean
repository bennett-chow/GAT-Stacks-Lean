import Continuation.DiracDiagonalParametrix.ScalarNormalization
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! The leading limit determined by a finite Gaussian polynomial and a linear remainder. -/
noncomputable section
open Filter
open scoped Topology
namespace GaussianFourier

/-- A linear remainder in a four-dimensional Gaussian expansion leaves the zeroth coefficient
as the exact limit after multiplication by t squared. -/
theorem tendsto_sq_smul_of_gaussian4_remainder (A : ℕ → ℂ) (N : ℕ) (H : ℝ → ℂ) (C : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖H t - (((4 * Real.pi * t) ^ (-2 : ℝ) : ℝ) : ℂ) *
        ∑ k ∈ Finset.range (N + 1), (t ^ k : ℝ) • A k‖ ≤ C * t) :
    Tendsto (fun t : ℝ => (t ^ 2 : ℝ) • H t) (𝓝[>] 0)
      (𝓝 ((((4 * Real.pi) ^ (-2 : ℝ) : ℝ) : ℂ) * A 0)) := by
  let P : ℝ → ℂ := fun t => ∑ k ∈ Finset.range (N + 1), (t ^ k : ℝ) • A k
  let E : ℝ → ℂ := fun t => H t - (((4 * Real.pi * t) ^ (-2 : ℝ) : ℝ) : ℂ) * P t
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hE : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun t => norm_nonneg (E t))) ?_
      (by simpa using ht.const_mul C)
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with t (ht0 : 0 < t) ht1
    exact h t ht0 ht1.le
  have hP : Tendsto P (𝓝[>] 0) (𝓝 (A 0)) := by
    have hc : Continuous P := by dsimp [P]; fun_prop
    have hzero : P 0 = A 0 := by simp [P, Finset.sum_range_succ']
    simpa only [hzero] using (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hsum := ((ht.pow 2).smul hE).add
    (hP.const_mul ((((4 * Real.pi) ^ (-2 : ℝ) : ℝ) : ℂ)))
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_smul, zero_add] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
  have hn := congrArg Complex.ofReal (Real.sq_mul_gaussian4 ht0)
  simp only [Complex.ofReal_mul] at hn
  dsimp only [E]
  simp only [Complex.real_smul]
  rw [mul_sub, ← mul_assoc, hn]
  ring

end GaussianFourier
