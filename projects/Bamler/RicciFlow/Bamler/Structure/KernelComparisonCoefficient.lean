/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.KernelProfile
import RicciFlow.Bamler.Structure.CenterGaussian

/-!
# Explicit coefficient of the normalized kernel power comparison

The coefficient combines the actual-center Gaussian constant, entropy
lower bound, half-mass selection, and kernel-profile normalization. Its
continuous dependence is proved before applying it to a geometric flow.
-/

noncomputable section
open RicciFlow.Bamler.Variance RicciFlow.Bamler.HeatKernelBootstrap
open scoped NNReal

namespace RicciFlow.Bamler.Structure

/-- Explicit coefficient for the unit-time kernel power comparison with an
entropy lower bound at the second pole. -/
def kernelPowerComparisonConstant (n : ℕ) (l Rmin Y D L0 L1 : ℝ) : ℝ :=
  let c : ℝ := kernelProfileLipschitz n 1 Rmin
  let A := Real.sqrt ((n : ℝ) / 2 - Rmin)
  let d := Real.sqrt (2 * (Hn n * L0)) + Real.sqrt (Hn n * L0) + D +
    Real.sqrt (Hn n * L1)
  (Real.exp (Y + A * Real.sqrt (Hn n * L1)) * centerGaussianConstant n l c d A /
    (1 / 2 : ℝ) ^ l) * Real.exp ((1 - l) * kernelProfileLogFactor n 1 Rmin)

/-- Positivity of the explicit power-comparison coefficient. -/
theorem kernelPowerComparisonConstant_pos (n : ℕ) (l Rmin Y D L0 L1 : ℝ) :
    0 < kernelPowerComparisonConstant n l Rmin Y D L0 L1 := by
  exact mul_pos (div_pos (mul_pos (Real.exp_pos _) (centerGaussianConstant_pos _ _ _ _ _))
    (Real.rpow_pos_of_pos (by norm_num) _)) (Real.exp_pos _)

/-- Continuous parameter families give a continuous power-comparison
coefficient whenever the exponent remains strictly between zero and one. -/
theorem continuous_kernelPowerComparisonConstant {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 0 < n) {l R Y D L0 L1 : X → ℝ}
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
    exact continuous_const.add (((continuous_logGradientKernelBound hn).log
      (fun r ↦ (logGradientKernelBound_pos n r).ne')).comp hR)
  dsimp only [kernelPowerComparisonConstant]
  apply Continuous.mul ?_ (((continuous_const.sub hl).mul hB).rexp)
  apply Continuous.div
    (((hY.add (hA.mul ((continuous_const.mul hL1).sqrt))).rexp).mul hcenter)
    (by fun_prop (disch := norm_num))
  intro x
  exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (l x)).ne'

/-- Coefficient when either common-reference pole entropy has the lower bound. -/
def kernelPowerComparisonOrConstant (n : ℕ) (l Rmin Y D L0 L1 : ℝ) : ℝ :=
  kernelPowerComparisonConstant n l Rmin
    (Y + (Real.sqrt ((n : ℝ) / 2 - Rmin) * D + (n : ℝ) / 2 * Real.log (1 + L1)))
    D L0 L1

/-- Positivity also holds after transferring the entropy bound between poles. -/
theorem kernelPowerComparisonOrConstant_pos (n : ℕ) (l Rmin Y D L0 L1 : ℝ) :
    0 < kernelPowerComparisonOrConstant n l Rmin Y D L0 L1 :=
  kernelPowerComparisonConstant_pos _ _ _ _ _ _ _

/-- Joint continuous dependence after the common-reference entropy transfer. -/
theorem continuous_kernelPowerComparisonOrConstant {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 0 < n) {l R Y D L0 L1 : X → ℝ}
    (hl : Continuous l) (hR : Continuous R) (hY : Continuous Y)
    (hD : Continuous D) (hL0 : Continuous L0) (hL1 : Continuous L1)
    (hl0 : ∀ x, 0 < l x) (hl1 : ∀ x, l x < 1) (hL1₀ : ∀ x, 0 ≤ L1 x) :
    Continuous (fun x ↦ kernelPowerComparisonOrConstant n (l x) (R x) (Y x)
      (D x) (L0 x) (L1 x)) := by
  have hlog : Continuous (fun x ↦ Real.log (1 + L1 x)) :=
    (continuous_const.add hL1).log (fun x ↦ (add_pos_of_pos_of_nonneg zero_lt_one (hL1₀ x)).ne')
  apply continuous_kernelPowerComparisonConstant hn hl hR _ hD hL0 hL1 hl0 hl1
  exact hY.add ((((continuous_const.sub hR).sqrt).mul hD).add
    (continuous_const.mul hlog))

end RicciFlow.Bamler.Structure
