import IndexTheory.Analysis.HeatWeightMoments

/-! Scalar estimates for the next actual residual bound. Negative powers
are encoded by inverse powers; no truncated subtraction replaces a pole.
The geometric amplitude bounds and original square identification stay open. -/

noncomputable section

namespace IndexTheory.SpinCIndex.ProResidualPowerConsumer

/-- A positive Gaussian gap absorbs every natural inverse-time pole with an
explicit (not necessarily sharp) constant, uniformly for all positive time. -/
theorem gaussian_inverse_power_bound {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (n : ℕ) :
    (t⁻¹) ^ n * Real.exp (-c / (2 * t)) ≤ (n.factorial : ℝ) / (c / 4) ^ n := by
  have h := Real.pow_mul_exp_neg_mul_le_halfTime
    (show 0 ≤ t⁻¹ by positivity) (show 0 < c / 2 by positivity) n
  have hex : Real.exp (-(c / 2 / 2) * t⁻¹) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hp : 0 ≤ (c / 2 / 2) * t⁻¹ := by positivity
    nlinarith
  have hbound := h.trans (mul_le_of_le_one_right (by positivity) hex)
  convert hbound using 1 <;> congr 1 <;> field_simp
  norm_num

/-- The worst cutoff weight has exactly the desired powers 4,2,0 after
zero, one or two spatial applications. The same constant works for every m. -/
theorem cutoff_inverse_power_bound {c e t : ℝ} (hc : 0 < c) (he : c ≤ e)
    (ht : 0 < t) (ht1 : t ≤ 1) (m j : ℕ) (hj : j ≤ 2) :
    t ^ m * (t⁻¹) ^ (3 + 2 * j) * Real.exp (-e / (2 * t)) ≤
      ((Nat.factorial 7 : ℝ) / (c / 4) ^ 7) * t ^ (4 - 2 * j) := by
  have hex : Real.exp (-e / (2 * t)) ≤ Real.exp (-c / (2 * t)) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg he) (by positivity)
  have hkernel : (t⁻¹) ^ 7 * Real.exp (-e / (2 * t)) ≤
      (Nat.factorial 7 : ℝ) / (c / 4) ^ 7 :=
    (mul_le_mul_of_nonneg_left hex (by positivity)).trans
      (gaussian_inverse_power_bound hc ht 7)
  have hm : t ^ m ≤ 1 := pow_le_one₀ ht.le ht1
  have hcore : t ^ m * ((t⁻¹) ^ 7 * Real.exp (-e / (2 * t))) ≤
      (Nat.factorial 7 : ℝ) / (c / 4) ^ 7 :=
    (mul_le_of_le_one_left (by positivity) hm).trans hkernel
  have hfactor : t ^ m * (t⁻¹) ^ (3 + 2 * j) * Real.exp (-e / (2 * t)) =
      (t ^ m * ((t⁻¹) ^ 7 * Real.exp (-e / (2 * t)))) * t ^ (4 - 2 * j) := by
    interval_cases j <;> norm_num <;> field_simp
  rw [hfactor]
  exact mul_le_mul_of_nonneg_right hcore (by positivity)

/-- The remaining cutoff weight has one fewer inverse-time factor and obeys
the same bound on 0<t<=1; both cutoff amplitudes can use a common constant. -/
theorem cutoff_lower_inverse_power_bound {c e t : ℝ} (hc : 0 < c) (he : c ≤ e)
    (ht : 0 < t) (ht1 : t ≤ 1) (m j : ℕ) (hj : j ≤ 2) :
    t ^ m * (t⁻¹) ^ (2 + 2 * j) * Real.exp (-e / (2 * t)) ≤
      ((Nat.factorial 7 : ℝ) / (c / 4) ^ 7) * t ^ (4 - 2 * j) := by
  have h := cutoff_inverse_power_bound hc he ht ht1 (m + 1) j hj
  convert h using 1
  rw [pow_succ]
  have hpow : (3 + 2 * j) = (2 + 2 * j) + 1 := by omega
  rw [hpow, pow_succ]
  field_simp

#check @gaussian_inverse_power_bound
#print axioms gaussian_inverse_power_bound
#check @cutoff_inverse_power_bound
#print axioms cutoff_inverse_power_bound
#check @cutoff_lower_inverse_power_bound
#print axioms cutoff_lower_inverse_power_bound

end IndexTheory.SpinCIndex.ProResidualPowerConsumer
