import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! # Polynomial heat weights away from zero time -/
noncomputable section
namespace Real

/-- A polynomial heat weight is dominated by an explicit multiple of the
half-time heat weight. The estimate also includes the zeroth moment. -/
theorem pow_mul_exp_neg_mul_le_halfTime {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (m : ℕ) :
    x ^ m * Real.exp (-t * x) ≤
      ((m.factorial : ℝ) / (t / 2) ^ m) * Real.exp (-(t / 2) * x) := by
  have hd : 0 < t / 2 := by positivity
  have hp := Real.pow_div_factorial_le_exp ((t / 2) * x) (mul_nonneg hd.le hx) m
  have hf : (0 : ℝ) < m.factorial := by positivity
  have h := (div_le_iff₀ hf).mp hp
  rw [mul_pow] at h
  have hscale : x ^ m ≤ ((m.factorial : ℝ) / (t / 2) ^ m) * Real.exp ((t / 2) * x) := by
    have hb : x ^ m * (t / 2) ^ m ≤ Real.exp ((t / 2) * x) * (m.factorial : ℝ) := by
      simpa only [mul_comm] using h
    calc
      _ ≤ (Real.exp ((t / 2) * x) * (m.factorial : ℝ)) / (t / 2) ^ m :=
        (le_div_iff₀ (pow_pos hd m)).mpr hb
      _ = _ := by ring
  have he : Real.exp ((t / 2) * x) * Real.exp (-t * x) =
      Real.exp (-(t / 2) * x) := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ (((m.factorial : ℝ) / (t / 2) ^ m) * Real.exp ((t / 2) * x)) *
        Real.exp (-t * x) := mul_le_mul_of_nonneg_right hscale (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, he]

/-- Summability at half time controls every polynomial spectral moment at time `t`. -/
theorem summable_pow_mul_exp_neg_mul_of_halfTime {ι : Type*}
    (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i) {t : ℝ} (ht : 0 < t)
    (hs : Summable (fun i => Real.exp (-(t / 2) * rate i))) (m : ℕ) :
    Summable (fun i => (rate i) ^ m * Real.exp (-t * rate i)) := by
  exact Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg (hrate i) m)
    (Real.exp_pos _).le) (fun i => pow_mul_exp_neg_mul_le_halfTime (hrate i) ht m)
      (hs.mul_left ((m.factorial : ℝ) / (t / 2) ^ m))

end Real
