/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Smooth representatives from rapid decay of the Fourier transform -/

noncomputable section
open Set MeasureTheory FourierTransform
open scoped FourierTransform ContDiff RealInnerProductSpace
namespace RicciFlow.VolumeDichotomy.ParabolicFourier
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private theorem contFourier {f : V → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf

private theorem integral_fourier_mul {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ ξ, 𝓕 f ξ * g ξ) = ∫ x, f x * 𝓕 g x := by
  have H := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
    Real.continuous_fourierChar continuous_inner hf hg
  rw [flip_innerₗ] at H
  exact H

private theorem integral_inverse_mul {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ ξ, 𝓕⁻ f ξ * g ξ) = ∫ x, f x * 𝓕⁻ g x := by
  have hs : (-innerₗ V).flip = -innerₗ V := by
    ext v w
    exact congrArg Neg.neg (real_inner_comm v w)
  have H := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -(innerₗ V))
    Real.continuous_fourierChar continuous_inner.neg hf hg
  rw [hs] at H
  exact H

/-- Fourier inversion almost everywhere for an integrable function whose transform is integrable. -/
theorem ae_eq_inverse {f : V → ℂ} (hf : Integrable f) (hF : Integrable (𝓕 f)) :
    f =ᵐ[volume] 𝓕⁻ (𝓕 f) := by
  have hc : Continuous (𝓕⁻ (𝓕 f)) := by
    change Continuous (fun x => 𝓕⁻ (𝓕 f) x)
    simp_rw [Real.fourierInv_eq_fourier_neg]
    exact (contFourier hF).comp continuous_neg
  apply ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable hc.locallyIntegrable
  intro φ hφ hφc
  let g : SchwartzMap V ℂ := (hφc.comp_left (g := Complex.ofReal) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ)
  have hg (x : V) : g x = (φ x : ℂ) := rfl
  have hInv : Integrable (𝓕⁻ (g : V → ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ g).integrable
  have hgInv : 𝓕 (𝓕⁻ (g : V → ℂ)) = g := by
    rw [← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourier_coe, fourier_fourierInv_eq]
  calc
    (∫ x, φ x • f x) = ∫ x, f x * 𝓕 (𝓕⁻ (g : V → ℂ)) x := by
      rw [hgInv]
      simp only [hg, mul_comm, Complex.real_smul]
    _ = ∫ ξ, 𝓕 f ξ * 𝓕⁻ (g : V → ℂ) ξ := (integral_fourier_mul hf hInv).symm
    _ = ∫ x, 𝓕⁻ (𝓕 f) x * g x := (integral_inverse_mul hF g.integrable).symm
    _ = ∫ x, φ x • 𝓕⁻ (𝓕 f) x := by simp only [hg, mul_comm, Complex.real_smul]

/-- Pointwise rapid Fourier decay yields one smooth representative for all derivative orders,
even when the original function is merely integrable. -/
theorem smooth_representative_of_fourier_decay {f : V → ℂ} (hf : Integrable f)
    (hdec : ∀ k : ℕ, ∃ C : ℝ, ∀ ξ : V, (1 + ‖ξ‖)^k * ‖𝓕 f ξ‖ ≤ C) :
    ContDiff ℝ ∞ (𝓕⁻ (𝓕 f)) ∧ f =ᵐ[volume] 𝓕⁻ (𝓕 f) := by
  have hmoment (n : ℕ) : Integrable (fun ξ : V => ‖ξ‖^n * ‖𝓕 f ξ‖) := by
    let d := Module.finrank ℝ V + 1
    obtain ⟨C,hC⟩ := hdec (n+d)
    have hd : (Module.finrank ℝ V : ℝ) < (d : ℝ) := by dsimp [d]; norm_cast; omega
    have hI := (integrable_one_add_norm (E := V) (μ := (volume : Measure V)) hd).const_mul C
    apply hI.mono' ((continuous_norm.pow n).mul (contFourier hf).norm).aestronglyMeasurable
    apply ae_of_all
    intro ξ
    have hpos : 0 < 1 + ‖ξ‖ := by positivity
    change ‖‖ξ‖^n * ‖𝓕 f ξ‖‖ ≤ C * (1 + ‖ξ‖) ^ (-(d : ℝ))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg ξ) n) (norm_nonneg _)),
      Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos d)]
    calc
      ‖ξ‖^n * ‖𝓕 f ξ‖ * (1 + ‖ξ‖)^d ≤
        (1 + ‖ξ‖)^n * ‖𝓕 f ξ‖ * (1 + ‖ξ‖)^d := by gcongr; linarith
      _ = (1 + ‖ξ‖)^(n+d) * ‖𝓕 f ξ‖ := by rw [pow_add]; ring
      _ ≤ C := hC ξ
  have hF : Integrable (𝓕 f) := by
    apply (integrable_norm_iff (contFourier hf).aestronglyMeasurable).mp
    simpa only [pow_zero, one_mul] using hmoment 0
  refine ⟨?_, ae_eq_inverse hf hF⟩
  change ContDiff ℝ ∞ (fun x => 𝓕⁻ (𝓕 f) x)
  simp_rw [Real.fourierInv_eq_fourier_neg]
  exact (Real.contDiff_fourier (N := ⊤) (fun n _ => hmoment n)).comp contDiff_neg

end RicciFlow.VolumeDichotomy.ParabolicFourier
