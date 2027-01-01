import SpinCIndex.evidence.ProResidualPowerConsumer

/-! Original-fiber norm estimates obtained from the proved rescaled Gaussian
bound. These scalar/norm lemmas do not identify an operator or residual. -/
noncomputable section
namespace IndexTheory.SpinCIndex.ProRescaledAmplitudeNormConsumer
open IndexTheory.SpinCIndex.ProResidualPowerConsumer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem weighted_norm_identity {t : ℝ} (ht : 0 < t)
    (x : V) (m a j : ℕ) :
    ‖(t ^ m * (t⁻¹) ^ a) • x‖ =
      (t ^ m * (t⁻¹) ^ (a + 2 * j)) * ‖t ^ (2 * j) • x‖ := by
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ t ^ m * (t⁻¹) ^ a),
    Real.norm_of_nonneg (pow_nonneg ht.le _), pow_add]
  have hi : (t⁻¹) ^ (2 * j) * t ^ (2 * j) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ ht.ne', one_pow]
  calc
    (t ^ m * (t⁻¹) ^ a) * ‖x‖ =
        (t ^ m * (t⁻¹) ^ a) * (((t⁻¹) ^ (2 * j) * t ^ (2 * j)) * ‖x‖) := by rw [hi, one_mul]
    _ = _ := by ring

/-- The Gaussian bound with two spatial powers rescaled gives the cutoff
phase-gradient weight, uniformly in all m and j<=2. -/
theorem rescaled_gaussian_cutoff_norm_bound
    {c e t Cb : ℝ} (hc : 0 < c) (he : c ≤ e) (ht : 0 < t) (ht1 : t ≤ 1)
    (hCb : 0 ≤ Cb) (x : V) (m j : ℕ) (hj : j ≤ 2)
    (hb : ‖t ^ (2 * j) • x‖ ≤ Cb * Real.exp (-e / (2 * t))) :
    ‖(t ^ m * (t⁻¹) ^ 3) • x‖ ≤
      (Cb * ((Nat.factorial 7 : ℝ) / (c / 4) ^ 7)) * t ^ (4 - 2 * j) := by
  rw [weighted_norm_identity ht x m 3 j]
  calc
    _ ≤ (t ^ m * (t⁻¹) ^ (3 + 2 * j)) * (Cb * Real.exp (-e / (2 * t))) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = Cb * (t ^ m * (t⁻¹) ^ (3 + 2 * j) * Real.exp (-e / (2 * t))) := by ring
    _ ≤ Cb * (((Nat.factorial 7 : ℝ) / (c / 4) ^ 7) * t ^ (4 - 2 * j)) :=
      mul_le_mul_of_nonneg_left (cutoff_inverse_power_bound hc he ht ht1 m j hj) hCb
    _ = _ := by ring

/-- The ordinary cutoff commutator uses one fewer inverse-time power and
retains the same explicit constant and uniform j<=2 output powers. -/
theorem rescaled_gaussian_lower_cutoff_norm_bound
    {c e t Cb : ℝ} (hc : 0 < c) (he : c ≤ e) (ht : 0 < t) (ht1 : t ≤ 1)
    (hCb : 0 ≤ Cb) (x : V) (m j : ℕ) (hj : j ≤ 2)
    (hb : ‖t ^ (2 * j) • x‖ ≤ Cb * Real.exp (-e / (2 * t))) :
    ‖(t ^ m * (t⁻¹) ^ 2) • x‖ ≤
      (Cb * ((Nat.factorial 7 : ℝ) / (c / 4) ^ 7)) * t ^ (4 - 2 * j) := by
  rw [weighted_norm_identity ht x m 2 j]
  calc
    _ ≤ (t ^ m * (t⁻¹) ^ (2 + 2 * j)) * (Cb * Real.exp (-e / (2 * t))) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = Cb * (t ^ m * (t⁻¹) ^ (2 + 2 * j) * Real.exp (-e / (2 * t))) := by ring
    _ ≤ Cb * (((Nat.factorial 7 : ℝ) / (c / 4) ^ 7) * t ^ (4 - 2 * j)) :=
      mul_le_mul_of_nonneg_left (cutoff_lower_inverse_power_bound hc he ht ht1 m j hj) hCb
    _ = _ := by ring

/-- The N=6 terminal amplitude has no negative phase; its rescaled Gaussian
bound gives the same powers 4,2,0 without any positive phase-gap premise. -/
theorem rescaled_gaussian_terminal_norm_bound
    {e t Cb : ℝ} (he : 0 ≤ e) (ht : 0 < t) (hCb : 0 ≤ Cb)
    (x : V) (j : ℕ) (hj : j ≤ 2)
    (hb : ‖t ^ (2 * j) • x‖ ≤ Cb * Real.exp (-e / (2 * t))) :
    ‖t ^ 4 • x‖ ≤ Cb * t ^ (4 - 2 * j) := by
  have hex : Real.exp (-e / (2 * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) (by positivity))
  have hh : ‖t ^ (2 * j) • x‖ ≤ Cb := hb.trans (mul_le_of_le_one_right hCb hex)
  have heq : t ^ 4 • x = t ^ (4 - 2 * j) • (t ^ (2 * j) • x) := by
    rw [smul_smul, ← pow_add]
    congr 2
    omega
  rw [heq, norm_smul, Real.norm_of_nonneg (pow_nonneg ht.le _)]
  exact (mul_le_mul_of_nonneg_left hh (pow_nonneg ht.le _)).trans_eq (mul_comm _ _)

#check @rescaled_gaussian_cutoff_norm_bound
#print axioms rescaled_gaussian_cutoff_norm_bound
#check @rescaled_gaussian_lower_cutoff_norm_bound
#print axioms rescaled_gaussian_lower_cutoff_norm_bound
#check @rescaled_gaussian_terminal_norm_bound
#print axioms rescaled_gaussian_terminal_norm_bound
end IndexTheory.SpinCIndex.ProRescaledAmplitudeNormConsumer
