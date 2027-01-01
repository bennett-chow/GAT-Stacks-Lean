/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Smoothability.Analysis.SignedKernelL2

/-! The first absolute moment of an actual signed first derivative of a
normalized dilation is independent of the positive dilation radius. The
coefficient follows from the chain rule and the actual Haar change of variables.
No first-order weak derivative or commutator identity is assumed. -/
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal NNReal
namespace Smoothability.FirstOrderKernelMoment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit mass-preserving dilation of a fixed real kernel. -/
@[expose] def dilateKernel (ρ : E → ℝ) (ε : ℝ) (x : E) : ℝ :=
  ε⁻¹ ^ Module.finrank ℝ E * ρ (ε⁻¹ • x)

/-- The derivative is the actual Fréchet derivative, including its extra
inverse-radius factor. -/
theorem fderiv_dilateKernel {ρ : E → ℝ} (hρ : Differentiable ℝ ρ)
    (ε : ℝ) (x v : E) :
    fderiv ℝ (dilateKernel ρ ε) x v =
      ε⁻¹ ^ (Module.finrank ℝ E + 1) * fderiv ℝ ρ (ε⁻¹ • x) v := by
  change fderiv ℝ (fun y => ε⁻¹ ^ Module.finrank ℝ E * ρ (ε⁻¹ • y)) x v = _
  let L : E →L[ℝ] E := ε⁻¹ • ContinuousLinearMap.id ℝ E
  have h := (((hρ (ε⁻¹ • x)).hasFDerivAt).comp x (L.hasFDerivAt)).const_mul
    (ε⁻¹ ^ Module.finrank ℝ E)
  have he := congrArg (fun T : E →L[ℝ] ℝ => T v) h.fderiv
  simpa only [L, _root_.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, map_smul,
    smul_eq_mul, pow_succ, mul_assoc, Function.comp_def] using he

/-- The absolute derivative moment integrand is exactly a mass-preserving
dilation; its sign was discarded only by the actual norm. -/
theorem norm_mul_norm_fderiv_dilateKernel {ρ : E → ℝ} (hρ : Differentiable ℝ ρ)
    {ε : ℝ} (hε : 0 < ε) (x v : E) :
    ‖x‖ * ‖fderiv ℝ (dilateKernel ρ ε) x v‖ =
      ε⁻¹ ^ Module.finrank ℝ E *
        (‖ε⁻¹ • x‖ * ‖fderiv ℝ ρ (ε⁻¹ • x) v‖) := by
  have h₁ : ‖ε⁻¹ ^ (Module.finrank ℝ E + 1)‖ = ε⁻¹ ^ (Module.finrank ℝ E + 1) :=
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hε.le) _)
  have h₂ : ‖ε⁻¹‖ = ε⁻¹ := Real.norm_of_nonneg (inv_nonneg.mpr hε.le)
  rw [fderiv_dilateKernel hρ, norm_mul, norm_smul, h₁, h₂, pow_succ]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]

/-- Haar change of variables proves that the explicit dilation preserves
mass; in particular it preserves a fixed unit mollifier's normalization. -/
theorem integral_dilateKernel (ρ : E → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ x, dilateKernel ρ ε x ∂μ) = ∫ x, ρ x ∂μ := by
  simp only [dilateKernel]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg μ ρ hε.le,
    smul_eq_mul, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hε.ne', one_pow, one_mul]

/-- The signed derivative's first absolute moment is independent of epsilon.
This equality uses the true derivative formula and Haar scaling. -/
theorem first_derivative_moment_dilate {ρ : E → ℝ} (hρ : Differentiable ℝ ρ)
    {ε : ℝ} (hε : 0 < ε) (v : E) :
    (∫ x, ‖x‖ * ‖fderiv ℝ (dilateKernel ρ ε) x v‖ ∂μ) =
      ∫ x, ‖x‖ * ‖fderiv ℝ ρ x v‖ ∂μ := by
  simp_rw [norm_mul_norm_fderiv_dilateKernel hρ hε]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg μ (fun x => ‖x‖ * ‖fderiv ℝ ρ x v‖) hε.le,
    smul_eq_mul, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hε.ne', one_pow, one_mul]

omit [FiniteDimensional ℝ E] in
/-- Compactly supported C1 kernels have finite derivative first moments. -/
theorem integrable_first_derivative_moment {ρ : E → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hcompact : HasCompactSupport ρ) (v : E) :
    Integrable (fun x => ‖x‖ * ‖fderiv ℝ ρ x v‖) μ := by
  have hc : Continuous (fun x => ‖x‖ * ‖fderiv ℝ ρ x v‖) :=
    continuous_norm.mul (((hρ.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm)
  exact hc.integrable_of_hasCompactSupport ((hcompact.fderiv_apply ℝ v).norm.mul_left)

/-- The radius-independent bound is a genuine nonnegative finite real number,
constructed from the fixed C1 kernel before epsilon is chosen. -/
theorem exists_uniform_first_derivative_moment {ρ : E → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hcompact : HasCompactSupport ρ) (v : E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε : ℝ, 0 < ε →
      Integrable (fun x => ‖x‖ * ‖fderiv ℝ (dilateKernel ρ ε) x v‖) μ ∧
      (∫ x, ‖x‖ * ‖fderiv ℝ (dilateKernel ρ ε) x v‖ ∂μ) = M := by
  refine ⟨∫ x, ‖x‖ * ‖fderiv ℝ ρ x v‖ ∂μ,
    integral_nonneg (fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _)), ?_⟩
  intro ε hε
  refine ⟨?_, first_derivative_moment_dilate μ (hρ.differentiable (by norm_num)) hε v⟩
  have hi := (integrable_first_derivative_moment μ hρ hcompact v ).comp_smul (inv_ne_zero hε.ne')
  have hi' := hi.const_mul (ε⁻¹ ^ Module.finrank ℝ E)
  apply hi'.congr
  exact Filter.Eventually.of_forall fun x =>
    (norm_mul_norm_fderiv_dilateKernel (hρ.differentiable (by norm_num)) hε x v).symm

/-- The same actual moment equality in the nonnegative integral used by Schur. -/
theorem lintegral_first_derivative_moment_dilate {ρ : E → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hcompact : HasCompactSupport ρ)
    {ε : ℝ} (hε : 0 < ε) (v : E) :
    (∫⁻ x, ‖x‖ₑ * ‖fderiv ℝ (dilateKernel ρ ε) x v‖ₑ ∂μ) =
      ENNReal.ofReal (∫ x, ‖x‖ * ‖fderiv ℝ ρ x v‖ ∂μ) := by
  obtain ⟨_, _, hall⟩ := exists_uniform_first_derivative_moment μ hρ hcompact v
  have hi := (hall ε hε).1
  have hn : 0 ≤ᵐ[μ] (fun x => ‖x‖ * ‖fderiv ℝ (dilateKernel ρ ε) x v‖) :=
    Filter.Eventually.of_forall fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    (∫⁻ x, ‖x‖ₑ * ‖fderiv ℝ (dilateKernel ρ ε) x v‖ₑ ∂μ) =
        ENNReal.ofReal (∫ x, ‖x‖ * ‖fderiv ℝ (dilateKernel ρ ε) x v‖ ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi hn]
      apply lintegral_congr
      intro x
      rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    _ = _ := congrArg ENNReal.ofReal
      (first_derivative_moment_dilate μ (hρ.differentiable (by norm_num)) hε v)

end Smoothability.FirstOrderKernelMoment


namespace Smoothability.FirstOrderKernelMoment
open Smoothability.SignedKernelL2
variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The actual signed first-derivative coefficient-difference kernel. -/
@[expose] def coefficientDerivativeKernel (a : E → V →L[ℝ] W) (ρ : E → ℝ)
    (ε : ℝ) (v : E) (z : E × E) : V →L[ℝ] W :=
  fderiv ℝ (dilateKernel ρ ε) (z.1 - z.2) v • (a z.1 - a z.2)

/-- The Lipschitz difference supplies the missing distance factor multiplying
an otherwise signed derivative kernel. -/
theorem coefficientDerivativeKernel_enorm_le
    {a : E → V →L[ℝ] W} {C : ℝ≥0} (ha : LipschitzWith C a)
    (ρ : E → ℝ) (ε : ℝ) (v x y : E) :
    ‖coefficientDerivativeKernel a ρ ε v (x, y)‖ₑ ≤
      C * (‖x-y‖ₑ * ‖fderiv ℝ (dilateKernel ρ ε) (x - y) v‖ₑ) := by
  have hd : ‖a x - a y‖ₑ ≤ C * ‖x-y‖ₑ := by
    simpa only [edist_eq_enorm_sub] using ha x y
  rw [coefficientDerivativeKernel, enorm_smul]
  calc
    ‖fderiv ℝ (dilateKernel ρ ε) (x - y) v‖ₑ * ‖a x-a y‖ₑ ≤
        ‖fderiv ℝ (dilateKernel ρ ε) (x - y) v‖ₑ * (C * ‖x-y‖ₑ) := mul_le_mul' le_rfl hd
    _ = _ := by ring

private theorem continuous_kernel_derivative {ρ : E → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (ε : ℝ) (v : E) : Continuous (fun x => fderiv ℝ (dilateKernel ρ ε) x v) := by
  simp_rw [fderiv_dilateKernel (hρ.differentiable (by norm_num))]
  exact continuous_const.mul
    (((hρ.continuous_fderiv (by norm_num)).comp (continuous_const.smul continuous_id)).clm_apply
      continuous_const)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]

/-- An actual uniform L2 estimate, with its constant chosen before both epsilon
and the arbitrary L2 input. It controls only the first of the two Friedrichs
commutator terms; the cancellation with rho_epsilon times derivative(a) is separate. -/
theorem exists_uniform_coefficient_derivative_kernel_bound
    {ρ : E → ℝ} (hρ : ContDiff ℝ 1 ρ) (hcompact : HasCompactSupport ρ)
    {a : E → V →L[ℝ] W} {C : ℝ≥0} (ha : LipschitzWith C a) (v : E) :
    ∃ L : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ u : E → V, MemLp u 2 μ →
      (∀ᵐ x ∂μ, Integrable (fun y => coefficientDerivativeKernel a ρ ε v (x, y) (u y)) μ) ∧
      MemLp (fun x => ∫ y, coefficientDerivativeKernel a ρ ε v (x, y) (u y) ∂μ) 2 μ ∧
      eLpNorm (fun x => ∫ y, coefficientDerivativeKernel a ρ ε v (x, y) (u y) ∂μ) 2 μ ^ 2 ≤
        (L : ℝ≥0∞) ^ 2 * eLpNorm u 2 μ ^ 2 := by
  let : IsNegInvariant μ := ⟨by
    change Measure.map (fun x : E => -x) μ = μ
    simpa only [neg_one_smul, abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one,
      ENNReal.ofReal_one, one_smul] using (map_addHaar_smul μ (r := (-1 : ℝ)) (by norm_num))⟩
  let M : ℝ≥0 := ⟨∫ x, ‖x‖ * ‖fderiv ℝ ρ x v‖ ∂μ,
    integral_nonneg (fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _))⟩
  refine ⟨C * M, ?_⟩
  intro ε hε u hu
  let w : E → ℝ≥0∞ := fun x => ‖x‖ₑ * ‖fderiv ℝ (dilateKernel ρ ε) x v‖ₑ
  have hw : Measurable w := measurable_enorm.mul
    (continuous_kernel_derivative hρ ε v).measurable.enorm
  have hmoment : (∫⁻ x, w x ∂μ) = M := by
    rw [lintegral_first_derivative_moment_dilate μ hρ hcompact hε v]
    exact ENNReal.ofReal_eq_coe_nnreal (by positivity)
  let k : E × E → ℝ≥0∞ := fun z => C * w (z.1-z.2)
  have hk : Measurable k := measurable_const.mul (hw.comp (measurable_fst.sub measurable_snd))
  have hrow (x : E) : (∫⁻ y, k (x, y) ∂μ) ≤ (C*M : ℝ≥0) := by
    simp only [k]
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_sub_left_eq_self, hmoment]
    simp only [ENNReal.coe_mul]
    exact le_rfl
  have hcol (y : E) : (∫⁻ x, k (x, y) ∂μ) ≤ (C*M : ℝ≥0) := by
    simp only [k]
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_sub_right_eq_self, hmoment]
    simp only [ENNReal.coe_mul]
    exact le_rfl
  have hkc : Continuous (coefficientDerivativeKernel a ρ ε v) :=
    ((continuous_kernel_derivative hρ ε v).comp (continuous_fst.sub continuous_snd)).smul
      ((ha.continuous.comp continuous_fst).sub (ha.continuous.comp continuous_snd))
  have hF : AEStronglyMeasurable
      (fun z : E × E => coefficientDerivativeKernel a ρ ε v z (u z.2)) (μ.prod μ) :=
    (ContinuousLinearMap.apply ℝ W).aestronglyMeasurable_comp₂
      hu.aestronglyMeasurable.comp_snd hkc.aestronglyMeasurable
  have hd (x y : E) :
      ‖coefficientDerivativeKernel a ρ ε v (x, y) (u y)‖ₑ ≤ k (x, y) * ‖u y‖ₑ :=
    ((coefficientDerivativeKernel a ρ ε v (x, y)).le_opENorm (u y)).trans
      (mul_le_mul' (coefficientDerivativeKernel_enorm_le ha ρ ε v x y) le_rfl)
  have hi := schur_ae_integrable hF hk hu (C*M) (C*M) hrow hcol hd
  obtain ⟨hm, hbound⟩ := schur_memLp_and_sq_bound hF hk hu (C*M) (C*M) hrow hcol hd
  exact ⟨hi, hm, by simpa only [pow_two] using hbound⟩

end Smoothability.FirstOrderKernelMoment
