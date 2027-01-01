/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Kernel.BootstrapCoefficientContinuity
import RicciFlow.Bamler.Structure.PrintedComparisonCoefficient
import RicciFlow.Bamler.Structure.SharpWeightedComparisonCoefficient

/-! # Continuous comparison coefficients in every dimension

The literal kernel-power and weighted-measure coefficients vary continuously
on their original parameter domains for every fixed natural dimension. The
printed zero-dimensional entropy loss vanishes before the continuity proof.
All ordered exponent values, including negative exponents, are retained.
-/
set_option autoImplicit false
noncomputable section
open RicciFlow.Bamler.Variance RicciFlow.Bamler.HeatKernelBootstrap
open scoped NNReal
namespace RicciFlow.Bamler.Structure
/-- Joint continuity of the power coefficient in every dimension. -/
theorem continuous_kernelPowerComparisonConstant_all_dimensions {X : Type*} [TopologicalSpace X]
    (n : ℕ) {l R Y D L0 L1 : X → ℝ}
    (hl : Continuous l) (hR : Continuous R) (hY : Continuous Y)
    (hD : Continuous D) (hL0 : Continuous L0) (hL1 : Continuous L1)
    (hl0 : ∀ x, 0 < l x) (hl1 : ∀ x, l x < 1) :
    Continuous (fun x ↦ kernelPowerComparisonConstant n (l x) (R x) (Y x)
      (D x) (L0 x) (L1 x)) := by
  have hc : Continuous (fun x ↦ (kernelProfileLipschitz n 1 (R x) : ℝ)) := by
    change Continuous (fun x ↦
      (2 / Real.sqrt 1 + Real.sqrt ((n : ℝ) / (2 * 1) - R x)) / 2)
    fun_prop
  have hA : Continuous (fun x ↦ Real.sqrt ((n : ℝ) / 2 - R x)) := by fun_prop
  have hd : Continuous (fun x ↦ Real.sqrt (2 * (Hn n * L0 x)) +
      Real.sqrt (Hn n * L0 x) + D x + Real.sqrt (Hn n * L1 x)) := by fun_prop
  have hcenter : Continuous (fun x ↦ centerGaussianConstant n (l x)
      (kernelProfileLipschitz n 1 (R x))
      (Real.sqrt (2 * (Hn n * L0 x)) + Real.sqrt (Hn n * L0 x) + D x +
        Real.sqrt (Hn n * L1 x)) (Real.sqrt ((n : ℝ) / 2 - R x))) :=
    (continuousOn_centerGaussianConstant n).comp_continuous
      (hl.prodMk (hc.prodMk (hd.prodMk hA)))
      (fun x ↦ ⟨hl0 x, hl1 x, kernelProfileLipschitz_pos n (by norm_num) (R x)⟩)
  have hB : Continuous (fun x ↦ kernelProfileLogFactor n 1 (R x)) := by
    unfold kernelProfileLogFactor
    simp only [mul_one, Real.one_rpow, Real.log_one, sub_zero]
    exact continuous_const.add (((continuous_logGradientKernelBound_all_dimensions n).log
      (fun r ↦ (logGradientKernelBound_pos n r).ne')).comp hR)
  dsimp only [kernelPowerComparisonConstant]
  apply Continuous.mul ?_ (((continuous_const.sub hl).mul hB).rexp)
  apply Continuous.div
    (((hY.add (hA.mul ((continuous_const.mul hL1).sqrt))).rexp).mul hcenter)
    (by fun_prop (disch := norm_num))
  intro x
  exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (l x)).ne'

/-- Joint continuity after the common-reference entropy transfer in every dimension. -/
theorem continuous_kernelPowerComparisonOrConstant_all_dimensions {X : Type*} [TopologicalSpace X]
    (n : ℕ) {l R Y D L0 L1 : X → ℝ}
    (hl : Continuous l) (hR : Continuous R) (hY : Continuous Y)
    (hD : Continuous D) (hL0 : Continuous L0) (hL1 : Continuous L1)
    (hl0 : ∀ x, 0 < l x) (hl1 : ∀ x, l x < 1) (hL1₀ : ∀ x, 0 ≤ L1 x) :
    Continuous (fun x ↦ kernelPowerComparisonOrConstant n (l x) (R x) (Y x)
      (D x) (L0 x) (L1 x)) := by
  have hlog : Continuous (fun x ↦ Real.log (1 + L1 x)) :=
    (continuous_const.add hL1).log (fun x ↦ (add_pos_of_pos_of_nonneg zero_lt_one (hL1₀ x)).ne')
  apply continuous_kernelPowerComparisonConstant_all_dimensions n hl hR _ hD hL0 hL1 hl0 hl1
  exact hY.add ((((continuous_const.sub hR).sqrt).mul hD).add
    (continuous_const.mul hlog))

/-- Joint continuity of the sharp power coefficient, including the zero time-budget face. -/
theorem continuous_kernelPowerComparisonSharpConstant_all_dimensions
    {X : Type*} [TopologicalSpace X]
    (n : ℕ) {l R D L0 L1 : X → ℝ}
    (hl : Continuous l) (hR : Continuous R) (hD : Continuous D)
    (hL0 : Continuous L0) (hL1 : Continuous L1)
    (hl0 : ∀ x, 0 < l x) (hl1 : ∀ x, l x < 1) (hL0₀ : ∀ x, 0 ≤ L0 x) :
    Continuous (fun x ↦ kernelPowerComparisonSharpConstant n (l x) (R x)
      (D x) (L0 x) (L1 x)) := by
  have hA : Continuous (fun x ↦ Real.sqrt ((n : ℝ) / 2 - R x)) := by fun_prop
  have hq : Continuous (fun x ↦ Real.sqrt (Hn n * L0 x)) := by fun_prop
  have hq2 : Continuous (fun x ↦ Real.sqrt (2 * (Hn n * L0 x))) := by fun_prop
  have hlog : Continuous (fun x ↦ Real.log (1 + L0 x)) :=
    (continuous_const.add hL0).log
      (fun x ↦ (add_pos_of_pos_of_nonneg zero_lt_one (hL0₀ x)).ne')
  apply continuous_kernelPowerComparisonConstant_all_dimensions n hl hR _ hD hL0 hL1 hl0 hl1
  exact (hA.mul ((continuous_const.mul hq).add hD)).add
    (hl.mul ((hA.mul (hq2.add hq)).add (continuous_const.mul hlog)))

/-- Joint continuity of the weighted coefficient on the ordered exponent domain. -/
theorem continuous_weightedKernelComparisonConstant_all_dimensions {X : Type*} [TopologicalSpace X]
    (n : ℕ) {α₀ α₁ R Y D L0 L1 : X → ℝ}
    (hα₀ : Continuous α₀) (hα₁ : Continuous α₁) (hR : Continuous R) (hY : Continuous Y)
    (hD : Continuous D) (hL0 : Continuous L0) (hL1 : Continuous L1)
    (hα : ∀ x, α₁ x < α₀ x) (hα₀1 : ∀ x, α₀ x < 1)
    (hL0₀ : ∀ x, 0 ≤ L0 x) (hL1₀ : ∀ x, 0 ≤ L1 x) :
    Continuous (fun x ↦ weightedKernelComparisonConstant n (α₀ x) (α₁ x) (R x) (Y x)
      (D x) (L0 x) (L1 x)) := by
  have hp (x) : 0 < 1 - α₁ x := sub_pos.mpr ((hα x).trans (hα₀1 x))
  have hl : Continuous (fun x ↦ (1 - α₀ x) / (1 - α₁ x)) :=
    (continuous_const.sub hα₀).div (continuous_const.sub hα₁) (fun x ↦ (hp x).ne')
  have hC := continuous_kernelPowerComparisonOrConstant_all_dimensions n hl hR hY hD hL0 hL1
    (fun x ↦ div_pos (sub_pos.mpr (hα₀1 x)) (hp x))
    (fun x ↦ (div_lt_one (hp x)).mpr (sub_lt_sub_left (hα x) 1)) hL1₀
  have hB (L : X → ℝ) (hL : Continuous L) (hL₀ : ∀ x, 0 ≤ L x) :
      Continuous (fun x ↦ (n : ℝ) / 2 * Real.log (4 * Real.pi * (1 + L x))) :=
    continuous_const.mul ((continuous_const.mul (continuous_const.add hL)).log
      (fun x ↦ (mul_pos (by positivity : 0 < 4 * Real.pi)
        (add_pos_of_pos_of_nonneg zero_lt_one (hL₀ x))).ne'))
  exact (hC.rpow (continuous_const.sub hα₁)
    (fun x ↦ Or.inl (kernelPowerComparisonOrConstant_pos n
      ((1 - α₀ x) / (1 - α₁ x)) (R x) (Y x) (D x) (L0 x) (L1 x)).ne')).mul
      ((hα₀.abs.mul (hB L0 hL0 hL0₀)).add (hα₁.abs.mul (hB L1 hL1 hL1₀))).rexp

/-- Joint continuity after inserting the original source time budgets in every dimension. -/
theorem continuous_structureComparisonConstant_all_dimensions {X : Type*} [TopologicalSpace X]
    (n : ℕ) {A Y D α₀ α₁ : X → ℝ}
    (hA : Continuous A) (hY : Continuous Y) (hD : Continuous D)
    (hα₀ : Continuous α₀) (hα₁ : Continuous α₁)
    (hα : ∀ x, α₁ x < α₀ x) (hα₀1 : ∀ x, α₀ x < 1) :
    Continuous (fun x ↦ structureComparisonConstant n (A x) (Y x) (D x) (α₀ x) (α₁ x)) := by
  apply continuous_weightedKernelComparisonConstant_all_dimensions n hα₀ hα₁ hA.neg hY hD
    (hD.pow 2) _ hα hα₀1 (fun x ↦ sq_nonneg (D x))
      (fun x ↦ (div_pos (mul_pos (kernelComparisonTimeScale_pos _ _)
        (sub_pos.mpr (hα x))) (sub_pos.mpr (hα₀1 x))).le)
  exact (((continuous_kernelComparisonTimeScale n).comp hA).mul (hα₀.sub hα₁)).div
    (continuous_const.sub hα₀) (fun x ↦ (sub_pos.mpr (hα₀1 x)).ne')

/-- Joint continuity of the printed entropy-scale coefficient in every dimension. -/
theorem continuous_structureComparisonPrintedConstant_all_dimensions
    {X : Type*} [TopologicalSpace X]
    (n : ℕ) {A Y D α₀ α₁ : X → ℝ}
    (hA : Continuous A) (hY : Continuous Y) (hD : Continuous D)
    (hα₀ : Continuous α₀) (hα₁ : Continuous α₁)
    (hA0 : ∀ x, 0 ≤ A x) (hα : ∀ x, α₁ x < α₀ x) (hα₀1 : ∀ x, α₀ x < 1) :
    Continuous (fun x ↦ structureComparisonPrintedConstant n
      (A x) (Y x) (D x) (α₀ x) (α₁ x)) := by
  by_cases hn : n = 0
  · subst n
    simpa only [structureComparisonPrintedConstant, Nat.cast_zero, zero_div, zero_mul,
      add_zero] using
      continuous_structureComparisonConstant_all_dimensions 0 hA hY hD hα₀ hα₁ hα hα₀1
  · exact continuous_structureComparisonPrintedConstant (Nat.pos_of_ne_zero hn)
      hA hY hD hα₀ hα₁ hA0 hα hα₀1


/-- Joint continuity of the sharp weighted coefficient in every dimension. -/
theorem continuous_weightedKernelComparisonSharpConstant_all_dimensions
    {X : Type*} [TopologicalSpace X]
    (n : ℕ) {α₀ α₁ R D L0 L1 : X → ℝ}
    (hα₀ : Continuous α₀) (hα₁ : Continuous α₁) (hR : Continuous R)
    (hD : Continuous D) (hL0 : Continuous L0) (hL1 : Continuous L1)
    (hα : ∀ x, α₁ x < α₀ x) (hα₀1 : ∀ x, α₀ x < 1)
    (hL0₀ : ∀ x, 0 ≤ L0 x) (hL1₀ : ∀ x, 0 ≤ L1 x) :
    Continuous (fun x ↦ weightedKernelComparisonSharpConstant n (α₀ x) (α₁ x) (R x)
      (D x) (L0 x) (L1 x)) := by
  have hp (x) : 0 < 1 - α₁ x := sub_pos.mpr ((hα x).trans (hα₀1 x))
  have hl : Continuous (fun x ↦ (1 - α₀ x) / (1 - α₁ x)) :=
    (continuous_const.sub hα₀).div (continuous_const.sub hα₁) (fun x ↦ (hp x).ne')
  have hC := continuous_kernelPowerComparisonSharpConstant_all_dimensions n hl hR hD hL0 hL1
    (fun x ↦ div_pos (sub_pos.mpr (hα₀1 x)) (hp x))
    (fun x ↦ (div_lt_one (hp x)).mpr (sub_lt_sub_left (hα x) 1)) hL0₀
  have hB (L : X → ℝ) (hL : Continuous L) (hL₀ : ∀ x, 0 ≤ L x) :
      Continuous (fun x ↦ (n : ℝ) / 2 * Real.log (4 * Real.pi * (1 + L x))) :=
    continuous_const.mul ((continuous_const.mul (continuous_const.add hL)).log
      (fun x ↦ (mul_pos (by positivity : 0 < 4 * Real.pi)
        (add_pos_of_pos_of_nonneg zero_lt_one (hL₀ x))).ne'))
  exact (hC.rpow (continuous_const.sub hα₁)
    (fun x ↦ Or.inl (kernelPowerComparisonSharpConstant_pos n
      ((1 - α₀ x) / (1 - α₁ x)) (R x) (D x) (L0 x) (L1 x)).ne')).mul
      ((hα₀.abs.mul (hB L0 hL0 hL0₀)).add (hα₁.abs.mul (hB L1 hL1 hL1₀))).rexp

end RicciFlow.Bamler.Structure
