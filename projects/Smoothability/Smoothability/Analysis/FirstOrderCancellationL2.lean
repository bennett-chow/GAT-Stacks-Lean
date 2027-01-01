/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Analysis.FirstOrderKernelMoment
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Actual quantitative L2 ingredients for the two-term Friedrichs cancellation.
The epsilon-independent derivative-kernel moment is imported from its frozen
producer; the ordinary kernel moment decays by genuine Haar scaling. -/
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal NNReal Topology
namespace Smoothability.FirstOrderCancellationL2
open Smoothability.FirstOrderKernelMoment Smoothability.SignedKernelL2
variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]

/-- The ordinary kernel's first absolute moment gains one positive radius. -/
theorem first_moment_dilate (ρ : E → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ x, ‖x‖ * ‖dilateKernel ρ ε x‖ ∂μ) =
      ε * ∫ x, ‖x‖ * ‖ρ x‖ ∂μ := by
  have he (x : E) : ‖x‖ * ‖dilateKernel ρ ε x‖ =
      ε * (ε⁻¹ ^ Module.finrank ℝ E * (‖ε⁻¹ • x‖ * ‖ρ (ε⁻¹ • x)‖)) := by
    rw [dilateKernel, norm_mul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hε.le) _),
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    field_simp
  simp_rw [he]
  rw [integral_const_mul, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg μ (fun x => ‖x‖ * ‖ρ x‖) hε.le,
    smul_eq_mul, ← mul_assoc (ε⁻¹ ^ Module.finrank ℝ E), ← mul_pow,
    inv_mul_cancel₀ hε.ne', one_pow, one_mul]

/-- Absolute mass is preserved by the actual positive dilation. -/
theorem absolute_mass_dilate (ρ : E → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ x, ‖dilateKernel ρ ε x‖ ∂μ) = ∫ x, ‖ρ x‖ ∂μ := by
  have he (x : E) : ‖dilateKernel ρ ε x‖ = dilateKernel (fun y => ‖ρ y‖) ε x := by
    simp only [dilateKernel, norm_mul,
      Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hε.le) _)]
  simp_rw [he]
  exact integral_dilateKernel μ _ hε

/-- The two absolute moments are finite for genuine continuous compact kernels;
their exact scaled values are available in the nonnegative Schur integrals. -/
theorem lintegral_dilate_moments {ρ : E → ℝ} (hρ : Continuous ρ)
    (hc : HasCompactSupport ρ) {ε : ℝ} (hε : 0 < ε) :
    (∫⁻ x, ‖dilateKernel ρ ε x‖ₑ ∂μ) = ENNReal.ofReal (∫ x, ‖ρ x‖ ∂μ) ∧
    (∫⁻ x, ‖x‖ₑ * ‖dilateKernel ρ ε x‖ₑ ∂μ) =
      ENNReal.ofReal ε * ENNReal.ofReal (∫ x, ‖x‖ * ‖ρ x‖ ∂μ) := by
  have hi : Integrable (fun x => ‖ρ x‖) μ :=
    hρ.norm.integrable_of_hasCompactSupport hc.norm
  have hwi : Integrable (fun x => ‖x‖ * ‖ρ x‖) μ :=
    (continuous_norm.mul hρ.norm).integrable_of_hasCompactSupport hc.norm.mul_left
  have hiε : Integrable (fun x => ‖dilateKernel ρ ε x‖) μ := by
    convert (hi.comp_smul (inv_ne_zero hε.ne')).const_mul (ε⁻¹ ^ Module.finrank ℝ E) using 1
    ext x
    simp only [dilateKernel, norm_mul,
      Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hε.le) _)]
  have hwiε : Integrable (fun x => ‖x‖ * ‖dilateKernel ρ ε x‖) μ := by
    convert ((hwi.comp_smul (inv_ne_zero hε.ne')).const_mul
      (ε⁻¹ ^ Module.finrank ℝ E)).const_mul ε using 1
    ext x
    simp only [dilateKernel, norm_mul, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hε.le) _),
      Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    field_simp
  constructor
  · rw [← absolute_mass_dilate μ ρ hε,
      ofReal_integral_eq_lintegral_ofReal hiε (Eventually.of_forall fun x => norm_nonneg _)]
    simp only [ofReal_norm]
  · rw [← ENNReal.ofReal_mul hε.le, ← first_moment_dilate μ ρ hε,
      ofReal_integral_eq_lintegral_ofReal hwiε (Eventually.of_forall fun x =>
        mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    apply lintegral_congr
    intro x
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]

/-- Translation-invariant scalar majorants give an actual operator-kernel L2
map with AE Bochner row integrability. This private adapter invokes Schur. -/
private theorem translation_kernel_bound
    (K : E × E → V →L[ℝ] W) (hK : Continuous K)
    (w : E → ℝ≥0∞) (hw : Measurable w) (L : ℝ≥0)
    (hmass : (∫⁻ x, w x ∂μ) ≤ L)
    (hdom : ∀ x y, ‖K (x, y)‖ₑ ≤ w (x - y))
    (u : E → V) (hu : MemLp u 2 μ) :
    (∀ᵐ x ∂μ, Integrable (fun y => K (x, y) (u y)) μ) ∧
    MemLp (fun x => ∫ y, K (x, y) (u y) ∂μ) 2 μ ∧
    eLpNorm (fun x => ∫ y, K (x, y) (u y) ∂μ) 2 μ ^ 2 ≤
      (L : ℝ≥0∞)^2 * eLpNorm u 2 μ ^ 2 := by
  let : IsNegInvariant μ := ⟨by
    change Measure.map (fun x : E => -x) μ = μ
    simpa only [neg_one_smul, abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one,
      ENNReal.ofReal_one, one_smul] using (map_addHaar_smul μ (r := (-1 : ℝ)) (by norm_num))⟩
  let k : E × E → ℝ≥0∞ := fun z => w (z.1-z.2)
  have hk : Measurable k := hw.comp (measurable_fst.sub measurable_snd)
  have hr (x : E) : (∫⁻ y, k (x, y) ∂μ) ≤ L := by
    simpa only [k, lintegral_sub_left_eq_self] using hmass
  have hc (y : E) : (∫⁻ x, k (x, y) ∂μ) ≤ L := by
    simpa only [k, lintegral_sub_right_eq_self] using hmass
  have hF : AEStronglyMeasurable (fun z : E×E => K z (u z.2)) (μ.prod μ) :=
    (ContinuousLinearMap.apply ℝ W).aestronglyMeasurable_comp₂
      hu.aestronglyMeasurable.comp_snd hK.aestronglyMeasurable
  have hd (x y : E) : ‖K (x, y) (u y)‖ₑ ≤ k (x, y) * ‖u y‖ₑ :=
    ((K (x, y)).le_opENorm (u y)).trans (mul_le_mul' (hdom x y) le_rfl)
  obtain ⟨hm, hb⟩ := schur_memLp_and_sq_bound hF hk hu L L hr hc hd
  exact ⟨schur_ae_integrable hF hk hu L L hr hc hd, hm, by simpa only [pow_two] using hb⟩

/-- Actual zeroth-order coefficient-difference kernel. -/
@[expose] def coefficientKernel (a : E → V →L[ℝ] W) (ρ : E → ℝ)
    (ε : ℝ) (z : E × E) : V →L[ℝ] W :=
  dilateKernel ρ ε (z.1-z.2) • (a z.1-a z.2)

/-- Actual derivative-coefficient term; the plus sign belongs to the separate
two-term integration-by-parts identity. -/
@[expose] def derivativeCoefficientKernel (a : E → V →L[ℝ] W) (ρ : E → ℝ)
    (ε : ℝ) (v : E) (z : E × E) : V →L[ℝ] W :=
  dilateKernel ρ ε (z.1-z.2) • (fderiv ℝ a z.2 v)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_dilate {ρ : E → ℝ} (hρ : Continuous ρ) (ε : ℝ) :
    Continuous (dilateKernel ρ ε) :=
  continuous_const.mul (hρ.comp (continuous_const.smul continuous_id))

/-- The actual zeroth commutator has an L2 bound proportional to epsilon,
with its fixed constant selected before epsilon and the arbitrary L2 input. -/
theorem exists_coefficient_kernel_linear_radius_bound
    {ρ : E → ℝ} (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    {a : E → V →L[ℝ] W} {C : ℝ≥0} (ha : LipschitzWith C a) :
    ∃ L : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ u : E → V, MemLp u 2 μ →
      (∀ᵐ x ∂μ, Integrable (fun y => coefficientKernel a ρ ε (x, y) (u y)) μ) ∧
      MemLp (fun x => ∫ y, coefficientKernel a ρ ε (x, y) (u y) ∂μ) 2 μ ∧
      eLpNorm (fun x => ∫ y, coefficientKernel a ρ ε (x, y) (u y) ∂μ) 2 μ ^ 2 ≤
        (ENNReal.ofReal ε * L)^2 * eLpNorm u 2 μ ^ 2 := by
  let M : ℝ≥0 := ⟨∫ x, ‖x‖ * ‖ρ x‖ ∂μ,
    integral_nonneg fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _)⟩
  refine ⟨C*M, ?_⟩
  intro ε hε u hu
  let w : E → ℝ≥0∞ := fun z => C * (‖z‖ₑ * ‖dilateKernel ρ ε z‖ₑ)
  have hK : Continuous (coefficientKernel a ρ ε) :=
    ((continuous_dilate hρ ε).comp (continuous_fst.sub continuous_snd)).smul
      ((ha.continuous.comp continuous_fst).sub (ha.continuous.comp continuous_snd))
  have hw : Measurable w := measurable_const.mul
    (measurable_enorm.mul (continuous_dilate hρ ε).measurable.enorm)
  have hm : (∫⁻ x, w x ∂μ) ≤ (ε.toNNReal*(C*M) : ℝ≥0) := by
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, (lintegral_dilate_moments μ hρ hc hε).2]
    have hM : ENNReal.ofReal (∫ x, ‖x‖ * ‖ρ x‖ ∂μ) = M :=
      ENNReal.ofReal_eq_coe_nnreal (by positivity)
    rw [hM, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.ofReal]
    exact le_of_eq (by ring)
  have hd (x y : E) : ‖coefficientKernel a ρ ε (x, y)‖ₑ ≤ w (x - y) := by
    have hdiff : ‖a x-a y‖ₑ ≤ C * ‖x-y‖ₑ := by
      simpa only [edist_eq_enorm_sub] using ha x y
    rw [coefficientKernel, enorm_smul]
    exact (mul_le_mul' le_rfl hdiff).trans_eq (by dsimp [w]; ring)
  obtain ⟨hi, hmem, hbd⟩ := translation_kernel_bound μ _ hK w hw (ε.toNNReal*(C*M)) hm hd u hu
  exact ⟨hi, hmem, by simpa only [ENNReal.coe_mul, ENNReal.ofReal] using hbd⟩

/-- The genuine derivative-coefficient kernel has an epsilon-independent L2
bound: the derivative bound is derived from Lipschitz regularity and the mass
bound is derived from actual Haar dilation. -/
theorem exists_derivative_coefficient_kernel_uniform_bound
    {ρ : E → ℝ} (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    {a : E → V →L[ℝ] W} (ha : ContDiff ℝ 1 a)
    {C : ℝ≥0} (hlip : LipschitzWith C a) (v : E) :
    ∃ L : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ u : E → V, MemLp u 2 μ →
      (∀ᵐ x ∂μ, Integrable (fun y => derivativeCoefficientKernel a ρ ε v (x, y) (u y)) μ) ∧
      MemLp (fun x => ∫ y, derivativeCoefficientKernel a ρ ε v (x, y) (u y) ∂μ) 2 μ ∧
      eLpNorm (fun x => ∫ y, derivativeCoefficientKernel a ρ ε v (x, y) (u y) ∂μ) 2 μ ^ 2 ≤
        (L : ℝ≥0∞)^2 * eLpNorm u 2 μ ^ 2 := by
  let N : ℝ≥0 := ⟨∫ x, ‖ρ x‖ ∂μ, integral_nonneg fun x => norm_nonneg _⟩
  refine ⟨(C*‖v‖₊)*N, ?_⟩
  intro ε hε u hu
  let w : E → ℝ≥0∞ := fun z => (C*‖v‖₊ : ℝ≥0) * ‖dilateKernel ρ ε z‖ₑ
  have hdcont : Continuous (fun z => fderiv ℝ a z v) :=
    (ha.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hK : Continuous (derivativeCoefficientKernel a ρ ε v) :=
    ((continuous_dilate hρ ε).comp (continuous_fst.sub continuous_snd)).smul
      (hdcont.comp continuous_snd)
  have hw : Measurable w := measurable_const.mul (continuous_dilate hρ ε).measurable.enorm
  have hm : (∫⁻ x, w x ∂μ) ≤ ((C*‖v‖₊)*N : ℝ≥0) := by
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, (lintegral_dilate_moments μ hρ hc hε).1]
    have hN : ENNReal.ofReal (∫ x, ‖ρ x‖ ∂μ) = N :=
      ENNReal.ofReal_eq_coe_nnreal (by positivity)
    simp only [hN, ENNReal.coe_mul]
    exact le_rfl
  have hd (x y : E) : ‖derivativeCoefficientKernel a ρ ε v (x, y)‖ₑ ≤ w (x - y) := by
    have hdv : ‖fderiv ℝ a y v‖ ≤ C * ‖v‖ :=
      ((fderiv ℝ a y).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hlip) (norm_nonneg _))
    have hdve : ‖fderiv ℝ a y v‖ₑ ≤ (C*‖v‖₊ : ℝ≥0) := by
      simpa only [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        ofReal_norm, ENNReal.coe_mul, enorm_eq_nnnorm] using ENNReal.ofReal_le_ofReal hdv
    rw [derivativeCoefficientKernel, enorm_smul]
    exact (mul_le_mul' le_rfl hdve).trans_eq (by dsimp [w]; ring)
  exact translation_kernel_bound μ _ hK w hw ((C*‖v‖₊)*N) hm hd u hu

/-- Actual L2 decay of the zeroth coefficient commutator for every L2 input,
as the positive radius tends to zero. -/
theorem tendsto_coefficient_kernel_eLpNorm_zero
    {ρ : E → ℝ} (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    {a : E → V →L[ℝ] W} {C : ℝ≥0} (ha : LipschitzWith C a)
    (u : E → V) (hu : MemLp u 2 μ) :
    Tendsto (fun ε : ℝ =>
      eLpNorm (fun x => ∫ y, coefficientKernel a ρ ε (x, y) (u y) ∂μ) 2 μ)
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  obtain ⟨L, hL⟩ := exists_coefficient_kernel_linear_radius_bound μ hρ hc ha
  have hb : ∀ ε : ℝ, 0 < ε →
      eLpNorm (fun x => ∫ y, coefficientKernel a ρ ε (x, y) (u y) ∂μ) 2 μ ≤
        (ENNReal.ofReal ε * L) * eLpNorm u 2 μ := by
    intro ε hε
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
    simpa only [ENNReal.rpow_ofNat, mul_pow] using (hL ε hε u hu).2.2
  have heps : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (show Tendsto (fun ε : ℝ => ε) (𝓝[Set.Ioi 0] 0) (𝓝 0) from nhdsWithin_le_nhds)
  have hb0 : Tendsto (fun ε : ℝ => (ENNReal.ofReal ε * L) * eLpNorm u 2 μ)
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    have h₁ := ENNReal.Tendsto.mul_const heps (Or.inr (show (L : ℝ≥0∞) ≠ ⊤ from ENNReal.coe_ne_top))
    have h₂ := ENNReal.Tendsto.mul_const h₁ (Or.inr hu.eLpNorm_ne_top)
    simpa only [zero_mul] using h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb0
    (Eventually.of_forall fun ε => zero_le) (eventually_mem_nhdsWithin.mono fun ε hε => hb ε hε)

end Smoothability.FirstOrderCancellationL2
