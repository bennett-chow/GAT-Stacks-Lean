/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import SectionCoefficient

/-! # Normalized anticanonical norms on a common regular label -/

noncomputable section
open AlgebraicGeometry CategoryTheory DifferentialGeometry.PDE.RicciFlow
namespace MMPCheck.Projective
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

private theorem reading_power (ℓ k : ℕ) (hl : 0 < ℓ)
    (c a b J : ℂ) (C H R ρ u : ℝ) (hp : 0 < H)
    (ha : a = c * b ^ k)
    (hu : u = C ^ (ℓ * k) * ‖a‖ ^ 2 / H ^ k)
    (hr : R * ρ = C * (‖b * J ^ ℓ‖ ^ 2 / H) ^ (1 / (ℓ : ℝ))) :
    u * (‖J‖ ^ 2) ^ (ℓ * k) = ‖c‖ ^ 2 * (R * ρ) ^ (ℓ * k) := by
  have hnonneg : 0 ≤ ‖b * J ^ ℓ‖ ^ 2 / H := div_nonneg (sq_nonneg _) hp.le
  rw [hu, ha, hr, mul_pow C, pow_mul (_ ^ (1 / (ℓ : ℝ))), one_div,
    Real.rpow_inv_natCast_pow hnonneg hl.ne', div_pow]
  simp only [norm_mul, norm_pow, pow_mul, mul_pow, div_eq_mul_inv]
  ring

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

/-- Recover the same target germ value and clear the reference volume
without dividing by the section, even at a zero. -/
theorem SectionReading.power {p : X ⟶ Y} {e : Y.functionField ≃+* X.functionField}
    (he : respects_stalks p e) {P : Sℂ ⟶ X} {s Δ : Y.functionField}
    (hΔ : Δ ≠ 0) {m : ℕ} {J : ℂ} {ρ R u : ℝ}
    (rd : SectionReading p e P s Δ m J ρ R u) :
    ∃ c : ℂ, SectionValue (P ≫ p) (s * Δ ^ m) c ∧
      u * (‖J‖ ^ 2) ^ m = ‖c‖ ^ 2 * (R * ρ) ^ m := by
  obtain ⟨ℓ, k, d, a, b, C, H, hl, rfl, _, hp, hb, h₁, h₂, hu, hr, hs⟩ := rd
  obtain ⟨c, hc, ha⟩ := section_coefficient p e he P s Δ hΔ ℓ k d a b hb h₁ h₂ hs
  exact ⟨c, hc, reading_power ℓ k hl c _ _ J C H R ρ u hp ha hu hr⟩

/-- The two Cartier indices and the positive normalization constants
can differ. Only the anticanonical degree and coordinate tuple are shared. -/
theorem section_comparison : SectionComparison := by
  intro X Z Y _ _ _ p r e f he hf P Q hy s Δ m J ρ R S u v hΔ hj hρ h₁ h₂
  obtain ⟨c, hc, hu⟩ := SectionReading.power he hΔ h₁
  obtain ⟨c', hc', hv⟩ := SectionReading.power hf hΔ h₂
  rw [hy] at hc
  have hh := hc.unique hc'
  rw [← hh] at hv
  apply mul_right_cancel₀ (pow_ne_zero m (pow_ne_zero 2 (norm_ne_zero_iff.mpr hj)))
  rw [mul_right_comm u, mul_right_comm v, hu, hv, mul_pow R, mul_pow S]
  ring

end MMPCheck.Projective
end
