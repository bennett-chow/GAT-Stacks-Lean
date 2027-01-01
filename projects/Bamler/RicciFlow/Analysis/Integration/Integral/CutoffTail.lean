/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Integral.CutoffIntegrability

/-! # Absolute tails from a lower majorant and cutoff flux -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
namespace RicciFlow.Analysis.Integration.Integral
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A cutoff flux and a tail bound for an integrable lower majorant control
both signs of the tail of a zero-mass integrable function. -/
theorem integral_complement_abs_le_of_cutoff
    {f v χ : X → ℝ} {S T : Set X} {D : ℝ}
    (hf : Integrable f μ) (hv : Integrable v μ)
    (hv0 : ∀ x, 0 ≤ v x) (hlower : ∀ x, -v x ≤ f x)
    (hχm : AEStronglyMeasurable χ μ) (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hχS : ∀ x ∈ S, χ x = 1) (hχT : ∀ x ∉ T, χ x = 0)
    (hzero : (∫ x, f x ∂μ) = 0) (hflux : |∫ x, χ x * f x ∂μ| ≤ D) :
    (∫ x in Tᶜ, |f x| ∂μ) ≤ D + 2 * ∫ x in Sᶜ, v x ∂μ := by
  classical
  have hc : AEStronglyMeasurable (fun x => 1 - χ x) μ :=
    aestronglyMeasurable_const.sub hχm
  have hc0 (x : X) : 0 ≤ 1 - χ x := sub_nonneg.mpr (hχ x).2
  have hcb : ∀ᵐ x ∂μ, ‖1 - χ x‖ ≤ 1 := Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hc0 x)]
    linarith only [(hχ x).1]
  have hcf := hf.bdd_mul hc hcb
  have hcfa := hf.abs.bdd_mul hc hcb
  have hcv := hv.bdd_mul hc hcb
  have hχf := hf.bdd_mul hχm (Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hχ x).1] using (hχ x).2)
  have hleft : (∫ x in Tᶜ, |f x| ∂μ) ≤ ∫ x, (1 - χ x) * |f x| ∂μ := by
    rw [← integral_indicator hT.compl]
    apply integral_mono_ae (hf.abs.indicator hT.compl) hcfa
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ Tᶜ
    · simp only [Set.indicator_of_mem hx, hχT x hx, sub_zero, one_mul, le_refl]
    · simp only [Set.indicator_of_notMem hx]
      exact mul_nonneg (hc0 x) (abs_nonneg _)
  have hvTail : (∫ x, (1 - χ x) * v x ∂μ) ≤ ∫ x in Sᶜ, v x ∂μ := by
    rw [← integral_indicator hS.compl]
    apply integral_mono_ae hcv (hv.indicator hS.compl)
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ S
    · simp only [hχS x hx, sub_self, zero_mul,
        Set.indicator_of_notMem (show x ∉ Sᶜ from fun h => h hx), le_refl]
    · rw [Set.indicator_of_mem hx]
      exact mul_le_of_le_one_left (hv0 x) (by linarith only [(hχ x).1])
  have hmiddle : (∫ x, (1 - χ x) * |f x| ∂μ) ≤
      ∫ x, (1 - χ x) * f x + 2 * ((1 - χ x) * v x) ∂μ := by
    apply integral_mono_ae hcfa (hcf.add (hcv.const_mul 2))
    apply Eventually.of_forall
    intro x
    change (1 - χ x) * |f x| ≤ (1 - χ x) * f x + 2 * ((1 - χ x) * v x)
    have ha : |f x| ≤ f x + 2 * v x :=
      abs_le.mpr ⟨by linarith only [hlower x], by linarith only [hv0 x]⟩
    nlinarith only [mul_le_mul_of_nonneg_left ha (hc0 x)]
  have hcfzero : (∫ x, (1 - χ x) * f x ∂μ) = -(∫ x, χ x * f x ∂μ) := by
    simp_rw [sub_mul, one_mul]
    rw [integral_sub hf hχf, hzero, zero_sub]
  rw [integral_add hcf (hcv.const_mul 2), integral_const_mul, hcfzero] at hmiddle
  exact hleft.trans (hmiddle.trans (add_le_add
    ((neg_le_abs _).trans hflux) (mul_le_mul_of_nonneg_left hvTail (by norm_num))))

end RicciFlow.Analysis.Integration.Integral
