/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedMaximum
import RicciFlow.VolumeDichotomy.SignedDissipationEstimates

/-! # Absorbing the derivative of the ramp in the signed multiplier estimate -/
namespace RicciFlow.VolumeDichotomy

/-- Half the favorable ramp-gradient square pays the derivative of the multiplier;
the remaining cost is quadratic in the axial derivative and the lower gap. -/
theorem signed_ramp_gradient_young {a C : ℝ} (ha : 0 < a) (C' X Y Z : ℝ)
    (hC : C' = C ^ 2 / a) :
    C * Z * (X + Y) ≤ a / 2 * Z ^ 2 + C' * (X ^ 2 + Y ^ 2) := by
  rw [hC]
  field_simp [ha.ne']
  nlinarith only [sq_nonneg (a*Z-C*(X+Y)),sq_nonneg (C*(X-Y))]

/-- The constants of the ramp can be fixed before N. On its changing-slope
region the term with Nθ is paid by the rotation and lower-gap dissipation.
The term with δ(1−θ) is paid by the strictly negative scalar reaction. -/
theorem signed_ramp_curvature_cost_absorbed
    {C d α β B W D : ℝ} (hC : 0 ≤ C) (hd : 0 < d) (hα : 0 < α) (hβ : 0 < β)
    (hD : 0 ≤ D) :
    ∃ c₂ c₃ : ℝ, 0 < c₂ ∧ 0 < c₃ ∧ ∀ N δ ρ θ J₂ X c v Qa : ℝ,
      0 ≤ N → 0 ≤ δ → ρ ≤ 1 / 2 → 0 ≤ θ → θ ≤ 1 →
      0 ≤ X → X ≤ B → 0 ≤ c → c ≤ 1 → N * c ≤ D → |v| ≤ W →
      J₂ ≤ c₂ * N * θ + c₃ * δ * (1 - θ) → β * δ ≤ -Qa →
      C * J₂ * (X ^ 2 + c ^ 2 * v ^ 2) ≤
        (d / 2) * θ * (N * X ^ 2 + α * c) + ((1 - ρ) / 2) * (1 - θ) * (-Qa) := by
  let L := max 1 (D*W^2/α)
  let B₁ := C*L
  let B₂ := C*(B^2+W^2)
  have hL : 1 ≤ L := le_max_left _ _
  have hB₁ : 0 ≤ B₁ := mul_nonneg hC (zero_le_one.trans hL)
  have hB₂ : 0 ≤ B₂ := mul_nonneg hC (add_nonneg (sq_nonneg _) (sq_nonneg _))
  let c₂ := d/(2*(1+B₁))
  let c₃ := β/(4*(1+B₂))
  have h₂ : 0 < c₂ := div_pos hd (by positivity)
  have h₃ : 0 < c₃ := div_pos hβ (by positivity)
  have hsmall₂ : c₂*B₁ ≤ d/2 := by
    have hx : c₂*(2*(1+B₁)) = d := div_mul_cancel₀ _ (by positivity)
    linarith only [hx,h₂]
  have hsmall₃ : c₃*B₂ ≤ β/4 := by
    have hx : c₃*(4*(1+B₂)) = β := div_mul_cancel₀ _ (by positivity)
    linarith only [hx,h₃]
  refine ⟨c₂,c₃,h₂,h₃,?_⟩
  intro N δ ρ θ J₂ X c v Qa hN hδ hρ hθ hθ' hX hXB hc hc1 hNc hv hJ hQ
  let H := X^2+c^2*v^2
  have hH : 0 ≤ H := add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hv₂ : v^2 ≤ W^2 := (sq_abs v) ▸ pow_le_pow_left₀ (abs_nonneg _) hv 2
  have hX₂ : X^2 ≤ B^2 := pow_le_pow_left₀ hX hXB 2
  have hc₂ : c^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hc hc1 2
  have hHcap : C*H ≤ B₂ := mul_le_mul_of_nonneg_left (add_le_add hX₂
    (calc c^2*v^2 ≤ 1*W^2 := mul_le_mul hc₂ hv₂ (sq_nonneg _) zero_le_one
          _ = W^2 := one_mul _)) hC
  have halpha : D*W^2 ≤ L*α := (div_le_iff₀ hα).mp (le_max_right _ _)
  have haux : N*c*v^2 ≤ D*W^2 := mul_le_mul hNc hv₂ (sq_nonneg _) hD
  have hNs : N*H ≤ L*(N*X^2+α*c) := by
    dsimp only [H]
    nlinarith only [mul_le_mul_of_nonneg_right (haux.trans halpha) hc,
      mul_le_mul_of_nonneg_right hL (mul_nonneg hN (sq_nonneg X))]
  have h₁paid : c₂*θ*(C*(N*H)) ≤ (d/2)*θ*(N*X^2+α*c) := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNs hC) h₂.le
    have h' := mul_le_mul_of_nonneg_right hsmall₂
      (add_nonneg (mul_nonneg hN (sq_nonneg X)) (mul_nonneg hα.le hc))
    dsimp only [B₁] at h'
    nlinarith only [mul_le_mul_of_nonneg_left h hθ,mul_le_mul_of_nonneg_left h' hθ]
  have h₂paid : c₃*(δ*(1-θ))*(C*H) ≤ ((1-ρ)/2)*(1-θ)*(-Qa) := by
    have h := (mul_le_mul_of_nonneg_left hHcap h₃.le).trans hsmall₃
    have hpay : β/4*δ ≤ ((1-ρ)/2)*(-Qa) := by
      have hcoef : 1/4 ≤ (1-ρ)/2 := by linarith
      nlinarith only [mul_le_mul hcoef hQ (mul_nonneg hβ.le hδ)
        (show 0 ≤ (1-ρ)/2 by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hδ (sub_nonneg.mpr hθ')),
      mul_le_mul_of_nonneg_right hpay (sub_nonneg.mpr hθ')]
  have hmain := mul_le_mul_of_nonneg_right hJ (mul_nonneg hC hH)
  change C*J₂*H ≤ _
  linarith only [hmain,h₁paid,h₂paid]

end RicciFlow.VolumeDichotomy
