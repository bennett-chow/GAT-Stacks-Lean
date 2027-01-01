import Continuation.DiracHeatKernel.HeatWeightMoments
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Absolute convergence of polynomially bounded heat series -/

noncomputable section

open Filter
open scoped Topology

namespace Real

/-- Half-time heat summability absorbs every power of `rate + 1`, including
the zero modes. The original spectral rates are unchanged. -/
theorem summable_one_add_pow_heat_of_halfTime {ι : Type*}
    (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i) {t : ℝ} (ht : 0 < t)
    (hs : Summable (fun i => Real.exp (-(t / 2) * rate i))) (m : ℕ) :
    Summable (fun i => (rate i + 1) ^ m * Real.exp (-t * rate i)) := by
  have hs' : Summable (fun i => Real.exp (-(t / 2) * (rate i + 1))) := by
    simpa only [mul_add, mul_one, Real.exp_add] using hs.mul_right (Real.exp (-(t / 2)))
  have hm := summable_pow_mul_exp_neg_mul_of_halfTime (fun i => rate i + 1)
    (fun i => add_nonneg (hrate i) zero_le_one) ht hs' m
  apply (hm.mul_left (Real.exp t)).congr
  intro i
  calc
    _ = (rate i + 1) ^ m * (Real.exp t * Real.exp (-t * (rate i + 1))) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- Heat decay at a later time is bounded by heat decay at an earlier time. -/
theorem exp_neg_mul_le_of_le_time {r δ t : ℝ} (hr : 0 ≤ r) (ht : δ ≤ t) :
    Real.exp (-t * r) ≤ Real.exp (-δ * r) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg ht) hr

end Real

namespace IndexTheory.SpinCIndex

variable {ι X F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Polynomially bounded vector coefficients have absolutely convergent
heat series at positive time, with an explicit scalar majorant. -/
theorem summable_norm_heat_smul_of_polynomial_bound
    (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i) (v : ι → F)
    (C : ℝ) (m : ℕ) (hv : ∀ i, ‖v i‖ ≤ C * (rate i + 1) ^ m)
    {t : ℝ} (ht : 0 < t) (hs : Summable (fun i => Real.exp (-(t / 2) * rate i))) :
    Summable (fun i => ‖Real.exp (-t * rate i) • v i‖) := by
  have hm := (Real.summable_one_add_pow_heat_of_halfTime rate hrate ht hs m).mul_left C
  apply Summable.of_nonneg_of_le (fun i => norm_nonneg _) _ hm
  intro i
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-t * rate i) * (C * (rate i + 1) ^ m) :=
      mul_le_mul_of_nonneg_left (hv i) (Real.exp_pos _).le
    _ = _ := by ring
end IndexTheory.SpinCIndex
