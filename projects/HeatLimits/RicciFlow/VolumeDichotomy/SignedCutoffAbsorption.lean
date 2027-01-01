/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedScalarSwitch

/-! # Paying the scalar cutoff errors after the exponent has been fixed -/
namespace RicciFlow.VolumeDichotomy

/-- On 3≤S≤4 the exact power slope pays the second line of the scalar-cost
identity once the joining width is small relative to p. The uniform hypotheses
need only a lower bound on H since the scalar cutoff is decreasing. -/
theorem signed_cutoff_second_line_absorbed
    {p B J : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hB : 0 ≤ B) (hJ : 0 ≤ J) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ S h dh H Z χ₁ χ₂ D ρ : ℝ,
      3 ≤ S → S ≤ 4 → 0 ≤ h → |dh| = p*h/S → -B ≤ H → 0 ≤ Z → Z ≤ B →
      -J ≤ χ₁ → χ₁ ≤ 0 → χ₂ ≤ J → 0 ≤ D → D ≤ 5*ρ → 0 ≤ ρ → ρ ≤ ρ₀ →
      D*(h*χ₁*H+(h*χ₂+2*dh*χ₁)*Z) ≤ |dh|/128 := by
  let ρ₀ := p/(10240*((1+B)*(1+J)))
  have hden : 0 < 10240*((1+B)*(1+J)) := by positivity
  refine ⟨ρ₀,div_pos hp hden,?_⟩
  intro S h dh H Z χ₁ χ₂ D ρ hS hS' hh hs hH hZ hZ' hχ₁ hχ₁' hχ₂ hD hD' hρ hρ'
  have hSpos : 0 < S := by linarith
  have hpow := (eq_div_iff hSpos.ne').mp hs
  have hdh : |dh| ≤ h := by
    nlinarith only [hpow,mul_le_mul_of_nonneg_right hp' hh,
      mul_nonneg (abs_nonneg dh) (show 0 ≤ S-1 by linarith)]
  have hlo : p*h ≤ 4*|dh| := by
    linarith only [hpow,mul_le_mul_of_nonneg_left hS' (abs_nonneg dh)]
  have h₁ : h*χ₁*H ≤ h*J*B := by
    have hr := mul_le_mul_of_nonpos_left hH (mul_nonpos_of_nonneg_of_nonpos hh hχ₁')
    have hj := mul_le_mul_of_nonneg_left (neg_le.mp hχ₁) hh
    nlinarith only [hr,mul_le_mul_of_nonneg_right hj hB]
  have h₂ : dh*χ₁ ≤ h*J := by
    calc
      _ ≤ |dh*χ₁| := le_abs_self _
      _ = |dh| * (-χ₁) := by rw [abs_mul,abs_of_nonpos hχ₁']
      _ ≤ h*J := mul_le_mul hdh (neg_le.mp hχ₁) (neg_nonneg.mpr hχ₁') hh
  have h₃ : (h*χ₂+2*dh*χ₁)*Z ≤ 3*(h*J)*B := by
    calc
      _ ≤ (3*(h*J))*Z := mul_le_mul_of_nonneg_right
        (by linarith only [mul_le_mul_of_nonneg_left hχ₂ hh,h₂]) hZ
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ' (by positivity)
  have hcost : h*χ₁*H+(h*χ₂+2*dh*χ₁)*Z ≤ 4*(h*J*B) := by linarith only [h₁,h₃]
  have hwidth := (le_div_iff₀ hden).mp hρ'
  have hjb : J*B ≤ (1+B)*(1+J) := by nlinarith only [hB,hJ]
  have hsmall : 10240*ρ*(J*B) ≤ p := by
    nlinarith only [hwidth,mul_le_mul_of_nonneg_left hjb hρ]
  nlinarith only [mul_le_mul_of_nonneg_left hcost hD,
    mul_le_mul_of_nonneg_right hD' (show 0 ≤ 4*(h*J*B) by positivity),
    mul_le_mul_of_nonneg_right hsmall hh,hlo]

/-- The remaining differentiated scalar cutoff costs at most another fixed
fraction of the power slope when the scalar gradient is small on the active ramp. -/
theorem signed_active_cutoff_gradient_absorbed
    {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C) :
    ∃ η : ℝ, 0 < η ∧ ∀ S h Z dh : ℝ, 3 ≤ S → S ≤ 4 → 0 ≤ h →
      |dh| = p*h/S → Z ≤ η → C*h*Real.sqrt Z ≤ |dh|/128 := by
  let r := p/(512*(C+1))
  have hr : 0 < r := div_pos hp (by positivity)
  refine ⟨r^2,sq_pos_of_pos hr,?_⟩
  intro S h Z dh hS hS' hh hs hZ
  have hroot := (Real.sqrt_le_sqrt hZ).trans_eq (Real.sqrt_sq hr.le)
  have h₁ : 512*(C+1)*r = p := by
    dsimp only [r]; field_simp [show (C+1) ≠ 0 by positivity]
  have h₂ := (eq_div_iff (by linarith : S ≠ 0)).mp hs
  nlinarith only [mul_le_mul_of_nonneg_left hroot (mul_nonneg hC hh),
    congrArg (fun u : ℝ => u*h) h₁,h₂,mul_nonneg hr.le hh,
    mul_le_mul_of_nonneg_left hS' (abs_nonneg dh)]

end RicciFlow.VolumeDichotomy
