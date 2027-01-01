/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.L2Space

/-! Multiplication by an actual bounded continuous scalar function acts as
a bounded linear operator on the actual L2 quotient. No finite total measure
is required. Its representative, norm bound and action on toLp classes are
proved through the pinned Holder bilinear-map construction. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal BoundedContinuousFunction
namespace BoundedContinuousFunction
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

def mulL2 (f : X →ᵇ ℝ) (μ : Measure X) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL μ ∞ 2 2 ((f.memLp_top).toLp f)

theorem coeFn_mulL2 (f : X →ᵇ ℝ) (μ : Measure X) (u : Lp ℝ 2 μ) :
    mulL2 f μ u =ᵐ[μ] fun x => f x * u x := by
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2)
    ((f.memLp_top (μ := μ)).toLp f) u, (f.memLp_top (μ := μ)).coeFn_toLp] with x hx hy
  exact hx.trans (by simp only [hy, ContinuousLinearMap.lsmul_apply, smul_eq_mul])

theorem norm_mulL2_le (f : X →ᵇ ℝ) (μ : Measure X) : ‖mulL2 f μ‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coeFn_mulL2 f μ u] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _)

theorem mulL2_toLp (f : X →ᵇ ℝ) {μ : Measure X} {g : X → ℝ} (hg : MemLp g 2 μ) :
    mulL2 f μ (hg.toLp g) = ((f.memLp_top).mul (r := 2) hg).toLp (fun x => f x * g x) := by
  apply Lp.ext
  filter_upwards [coeFn_mulL2 f μ (hg.toLp g), hg.coeFn_toLp,
    ((f.memLp_top).mul (r := 2) hg).coeFn_toLp] with x hx hy hz
  exact hx.trans ((congrArg (fun z => f x * z) hy).trans hz.symm)
end BoundedContinuousFunction

namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X]

theorem MemLp.lintegral_nnnorm_sq_eq_norm_toLp_sq {μ : Measure X} {g : X → ℝ}
    (hg : MemLp g 2 μ) :
    (∫⁻ x, (‖g x‖₊ : ℝ≥0∞) ^ 2 ∂μ) = ENNReal.ofReal (‖hg.toLp g‖ ^ 2) := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
    hg.aestronglyMeasurable
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at h
  simp only [enorm_eq_nnnorm] at h
  rw [← h]
  rw [Lp.norm_toLp, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hg.eLpNorm_ne_top]
end MeasureTheory
