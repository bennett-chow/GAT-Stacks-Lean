import IndexTheory.SpinCIndex.SmoothEnergyCore

/-! Convert the original first-order Peetre estimate to the shifted quadratic
coercivity contract used by the energy resolvent, without changing norms. -/

noncomputable section
namespace IndexTheory.SpinCIndex.ProPeetreEnergyConsumer

/-- A uniform Peetre lower estimate supplies positive shifted energy
coercivity. The constant is chosen before the original domain vector. -/
theorem shifted_energy_coercive_of_peetre
    {𝕜 V H F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ v, ‖v‖ ≤ B * (‖D v‖ + ‖i v‖)) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2 := by
  have hpos : 0 < 2 * (B + 1) ^ 2 := by positivity
  refine ⟨(2 * (B + 1) ^ 2)⁻¹, inv_pos.mpr hpos, ?_⟩
  intro v
  have hsq : ‖v‖ ^ 2 ≤ (B * (‖D v‖ + ‖i v‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hbound v) 2
  have hsum : (‖D v‖ + ‖i v‖) ^ 2 ≤ 2 * (‖i v‖ ^ 2 + ‖D v‖ ^ 2) := by
    nlinarith [sq_nonneg (‖D v‖ - ‖i v‖)]
  have hBsq : B ^ 2 ≤ (B + 1) ^ 2 := by nlinarith
  have henergy : ‖v‖ ^ 2 ≤ (2 * (B + 1) ^ 2) * (‖i v‖ ^ 2 + ‖D v‖ ^ 2) := by
    calc
      ‖v‖ ^ 2 ≤ B ^ 2 * (‖D v‖ + ‖i v‖) ^ 2 := by simpa only [mul_pow] using hsq
      _ ≤ B ^ 2 * (2 * (‖i v‖ ^ 2 + ‖D v‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg B)
      _ ≤ (B + 1) ^ 2 * (2 * (‖i v‖ ^ 2 + ‖D v‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right hBsq (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (2 * (B + 1) ^ 2)⁻¹ *
        ((2 * (B + 1) ^ 2) * (‖i v‖ ^ 2 + ‖D v‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left henergy (inv_nonneg.mpr hpos.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

#check @shifted_energy_coercive_of_peetre
#print axioms shifted_energy_coercive_of_peetre

end IndexTheory.SpinCIndex.ProPeetreEnergyConsumer
