import SpinCIndex.evidence.ProResidualPowerConsumer

/-! Finite norm assembly with the exact four-dimensional heat prefactor.
This pure norm lemma consumes separate component estimates and does not identify
the geometric residual; that identity is proved in original-carrier consumers. -/
noncomputable section
namespace IndexTheory.SpinCIndex.ProResidualFiniteNormConsumer

/-- The four-dimensional Gaussian prefactor has exactly two inverse powers
of time. This equality also respects Lean's total conventions at zero. -/
theorem gaussian_prefactor_four (t : ℝ) :
    (4 * Real.pi * t) ^ ((-4 : ℝ) / 2) = ((4 * Real.pi)^2)⁻¹ * (t⁻¹)^2 := by
  rw [show (-4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg_natCast]
  simp only [zpow_neg, zpow_natCast, mul_pow, mul_inv_rev, inv_pow]
  ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The actual N=6 three-amplitude finite expression is bounded by the sum
of its component constants; all seven coefficients and the heat normalization
are retained. Negative time powers are genuine reciprocals. -/
theorem residual_six_finite_norm_bound
    {t : ℝ} (ht : 0 < t) (j : ℕ) (X : V) (Y Z : ℕ → V)
    (CT : ℝ) (CB CC : ℕ → ℝ)
    (hT : ‖t^4 • X‖ ≤ CT * t^(4 - 2*j))
    (hB : ∀ k ∈ Finset.range 7, ‖(t^k * (t⁻¹)^2) • Y k‖ ≤ CB k * t^(4 - 2*j))
    (hC : ∀ k ∈ Finset.range 7, ‖(t^k * (t⁻¹)^3) • Z k‖ ≤ CC k * t^(4 - 2*j)) :
    let pref := (4 * Real.pi * t) ^ ((-4 : ℝ) / 2)
    ‖(-pref * t^6) • X + ∑ k ∈ Finset.range 7, (pref * t^k) • (Y k + t⁻¹ • Z k)‖ ≤
      (((4 * Real.pi)^2)⁻¹ * (CT + ∑ k ∈ Finset.range 7, (CB k + CC k))) * t^(4 - 2*j) := by
  let c : ℝ := ((4 * Real.pi)^2)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (sq_nonneg _)
  have hterm : -(c * (t⁻¹)^2) * t^6 = c * (-t^4) := by
    field_simp [ht.ne']
  have heq : (-((4 * Real.pi * t) ^ ((-4 : ℝ) / 2)) * t^6) • X +
      ∑ k ∈ Finset.range 7, (((4 * Real.pi * t) ^ ((-4 : ℝ) / 2)) * t^k) • (Y k + t⁻¹ • Z k) =
      c • ((-t^4) • X + ∑ k ∈ Finset.range 7,
        ((t^k * (t⁻¹)^2) • Y k + (t^k * (t⁻¹)^3) • Z k)) := by
    rw [gaussian_prefactor_four]
    change (-(c * (t⁻¹)^2) * t^6) • X + _ = _
    rw [hterm, smul_add, Finset.smul_sum, mul_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    simp only [smul_add, smul_smul]
    module
  dsimp only
  rw [heq, norm_smul, Real.norm_of_nonneg hc]
  have hsum : ‖(-t^4) • X + ∑ k ∈ Finset.range 7,
      ((t^k * (t⁻¹)^2) • Y k + (t^k * (t⁻¹)^3) • Z k)‖ ≤
      (CT + ∑ k ∈ Finset.range 7, (CB k + CC k)) * t^(4 - 2*j) := by
    calc
      _ ≤ ‖(-t^4) • X‖ + ‖∑ k ∈ Finset.range 7,
          ((t^k * (t⁻¹)^2) • Y k + (t^k * (t⁻¹)^3) • Z k)‖ := norm_add_le _ _
      _ ≤ ‖t^4 • X‖ + ∑ k ∈ Finset.range 7,
          ‖(t^k * (t⁻¹)^2) • Y k + (t^k * (t⁻¹)^3) • Z k‖ := by
        rw [neg_smul, norm_neg]
        apply add_le_add (le_refl _)
        exact norm_sum_le _ _
      _ ≤ CT * t^(4 - 2*j) + ∑ k ∈ Finset.range 7, (CB k + CC k) * t^(4 - 2*j) := by
        apply add_le_add hT
        apply Finset.sum_le_sum
        intro k hk
        exact (norm_add_le _ _).trans ((add_le_add (hB k hk) (hC k hk)).trans_eq (add_mul _ _ _).symm)
      _ = _ := by rw [← Finset.sum_mul, ← add_mul]
  exact (mul_le_mul_of_nonneg_left hsum hc).trans_eq (mul_assoc _ _ _).symm

#check @gaussian_prefactor_four
#print axioms gaussian_prefactor_four
#check @residual_six_finite_norm_bound
#print axioms residual_six_finite_norm_bound
end IndexTheory.SpinCIndex.ProResidualFiniteNormConsumer
