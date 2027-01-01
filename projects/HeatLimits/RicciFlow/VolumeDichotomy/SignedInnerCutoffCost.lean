/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedCutoffAbsorption
import RicciFlow.VolumeDichotomy.SignedMultiplierDerivatives

/-! # The fixed scalar cutoff and all costs on the decreasing power transition -/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- The actual cutoff used in the global correction is decreasing and has jointly
bounded first and second derivatives on the scalar band. -/
theorem signed_scalar_cutoff_derivative_bounds :
    let χ := fun s : ℝ => Real.smoothTransition (4-s)
    ∃ J : ℝ, 0 ≤ J ∧ ∀ s ∈ Icc (3:ℝ) 4,
      -J ≤ deriv χ s ∧ deriv χ s ≤ 0 ∧ deriv (deriv χ) s ≤ J := by
  intro χ
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have h₁ := (contDiff_infty_iff_deriv.mp hχ).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image
    (h₁.continuous.abs.continuousOn : ContinuousOn (fun s => |deriv χ s|) (Icc 3 4))
  obtain ⟨D,hD⟩ := isCompact_Icc.bddAbove_image
    (h₂.continuous.continuousOn : ContinuousOn (deriv (deriv χ)) (Icc 3 4))
  have hanti : Antitone χ := fun a b hab => Real.smoothTransition.monotone (sub_le_sub_left hab 4)
  refine ⟨max 0 (max B D),le_max_left _ _,?_⟩
  intro s hs
  have hs₁ : |deriv χ s| ≤ max 0 (max B D) :=
    (hB ⟨s,hs,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  exact ⟨(abs_le.mp hs₁).1,hanti.deriv_nonpos,
    (hD ⟨s,hs,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- The signed cutoff costs and the residual positive scalar reaction fit inside
the first-line margin on the entire 3≤S≤4 transition. Only the active part of the
gradient cost needs the additional small-gradient bound. -/
theorem signed_inner_cutoff_cost_combination {p S h dh χ θ ρ Qa K D H Z C χ₁ χ₂ ddh : ℝ}
    (hS : 0 < S) (hS' : S ≤ 4) (hh : 0 ≤ h) (hpow : |dh| = p * h / S)
    (hχ : χ ∈ Icc 0 1) (hρ : ρ ∈ Icc 0 1) (hp : 0 < p) (hq : Qa ≤ p / 512)
    (hfirst : K * (dh * H + ddh * Z) + C * Real.sqrt Z * |dh| ≤ -|dh| / 16)
    (hsecond : D * (h * χ₁ * H + (h * χ₂ + 2 * dh * χ₁) * Z) ≤ |dh| / 128)
    (hactive : C * θ * h * Real.sqrt Z ≤ |dh| / 128) :
    h * (1 - χ) * (1 - ρ) * Qa + K * (dh * H + ddh * Z) +
      D * (h * χ₁ * H + (h * χ₂ + 2 * dh * χ₁) * Z) +
      C * Real.sqrt Z * |dh| + C * θ * h * Real.sqrt Z ≤ -|dh| / 32 := by
  have hcoef : 0 ≤ h*(1-χ)*(1-ρ) := by
    exact mul_nonneg (mul_nonneg hh (sub_nonneg.mpr hχ.2)) (sub_nonneg.mpr hρ.2)
  have hle : h*(1-χ)*(1-ρ) ≤ h := by
    apply (mul_le_of_le_one_right (mul_nonneg hh (sub_nonneg.mpr hχ.2))
      (sub_le_self _ hρ.1)).trans
    exact mul_le_of_le_one_right hh (sub_le_self _ hχ.1)
  have hp4 : p*h ≤ 4*|dh| := by
    linarith only [(eq_div_iff hS.ne').mp hpow,mul_le_mul_of_nonneg_left hS' (abs_nonneg dh)]
  have hsmall : h*(1-χ)*(1-ρ)*Qa ≤ |dh|/128 := by
    apply (mul_le_mul_of_nonneg_left hq hcoef).trans
    nlinarith only [hp4,mul_le_mul_of_nonneg_right hle hp.le]
  linarith only [hfirst,hsecond,hactive,hsmall,abs_nonneg dh]

end RicciFlow.VolumeDichotomy
