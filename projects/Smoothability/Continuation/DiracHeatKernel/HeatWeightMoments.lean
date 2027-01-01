import Continuation.DiracHeatSummability.HeatWeightSummability

/-! # Polynomial heat moments from half-time summability -/

noncomputable section
namespace Real

/-- Summability at half time controls every polynomial spectral moment at time `t`. -/
theorem summable_pow_mul_exp_neg_mul_of_halfTime {ι : Type*}
    (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i) {t : ℝ} (ht : 0 < t)
    (hs : Summable (fun i => Real.exp (-(t / 2) * rate i))) (m : ℕ) :
    Summable (fun i => (rate i) ^ m * Real.exp (-t * rate i)) := by
  exact Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg (hrate i) m)
    (Real.exp_pos _).le) (fun i => pow_mul_exp_neg_mul_le_halfTime (hrate i) ht m)
      (hs.mul_left ((m.factorial : ℝ) / (t / 2) ^ m))

end Real
