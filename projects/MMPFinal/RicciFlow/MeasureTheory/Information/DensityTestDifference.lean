/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import RicciFlow.Analysis.Integration.ProductEnergy
import RicciFlow.Analysis.Integration.CoefficientBudget

/-!
# Test expectations from density differences

For actual finite measures with absolute continuity, bounded tests are
controlled by the density L1 difference. Square-integrable tests satisfy
a two-moment Cauchy--Schwarz bound. Uniform moments therefore upgrade
vanishing density differences to convergence of actual test integrals,
without requiring a transport-space representation.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace MeasureTheory
/-- A bounded measurable test is stable under the full density L1 difference. -/
theorem abs_integral_sub_le_mul_density_difference_of_bounded
    {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hac : μ ≪ ν)
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f ν)
    {C : ℝ} (hC : ∀ᵐ x ∂ν, |f x| ≤ C) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤
      C * (∫ x, |(μ.rnDeriv ν x).toReal - 1| ∂ν) := by
  have hiν : Integrable f ν := (integrable_const C).mono' hf
    (by simpa only [Real.norm_eq_abs] using hC)
  have hCμ : ∀ᵐ x ∂μ, |f x| ≤ C := hac.ae_le hC
  have hiμ : Integrable f μ := (integrable_const C).mono'
    (AEStronglyMeasurable.mono_ac hac hf)
    (by simpa only [Real.norm_eq_abs] using hCμ)
  have hr : Integrable (fun x => (μ.rnDeriv ν x).toReal) ν :=
    Measure.integrable_toReal_rnDeriv
  have hb := integrable_mul_and_integral_abs_le_of_bounded hf
    (hr.sub (integrable_const 1)) hC
  have hI : (∫ x, f x * ((μ.rnDeriv ν x).toReal - 1) ∂ν) =
      (∫ x, f x ∂μ) - ∫ x, f x ∂ν := by
    simp_rw [mul_sub, mul_one, mul_comm (f _)]
    rw [integral_sub ((integrable_toReal_rnDeriv_mul_iff hac).2 hiμ) hiν,
      integral_toReal_rnDeriv_mul hac]
  have hbound := abs_integral_le_integral_abs.trans hb.2
  simpa only [Pi.sub_apply, hI] using hbound
end MeasureTheory

namespace MeasureTheory
/-- Second moments and the full density difference control an unbounded test expectation. -/
theorem abs_integral_sub_le_sqrt_moments_mul_sqrt_density_difference
    {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hac : μ ≪ ν)
    {f : Ω → ℝ} (hfμ : MemLp f 2 μ) (hfν : MemLp f 2 ν) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤
      Real.sqrt ((∫ x, f x ^ 2 ∂μ) + ∫ x, f x ^ 2 ∂ν) *
        Real.sqrt (∫ x, |(μ.rnDeriv ν x).toReal - 1| ∂ν) := by
  have hiμ := hfμ.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hiν := hfν.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hr : Integrable (fun x => (μ.rnDeriv ν x).toReal) ν :=
    Measure.integrable_toReal_rnDeriv
  have hi2 : Integrable (fun x => (μ.rnDeriv ν x).toReal * f x ^ 2) ν :=
    (integrable_toReal_rnDeriv_mul_iff hac).2 hfμ.integrable_sq
  have he : Integrable (fun x => f x ^ 2 * ((μ.rnDeriv ν x).toReal + 1)) ν := by
    convert hi2.add hfν.integrable_sq using 1
    funext x
    simp only [Pi.add_apply]
    ring
  have hb := integrable_and_integral_abs_le_sqrt_mul_of_sq_le
    (hfν.aestronglyMeasurable.mul (hr.sub (integrable_const 1)).aestronglyMeasurable)
    he (hr.sub (integrable_const 1)).abs
    (Eventually.of_forall fun x => mul_nonneg (sq_nonneg (f x))
      (add_nonneg ENNReal.toReal_nonneg zero_le_one))
    (Eventually.of_forall fun x => abs_nonneg ((μ.rnDeriv ν x).toReal - 1))
    (Eventually.of_forall fun x => by
      let r := (μ.rnDeriv ν x).toReal
      have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
      have hab : |r - 1| ≤ r + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hs : (r - 1) ^ 2 ≤ (r + 1) * |r - 1| := by
        nlinarith [mul_le_mul_of_nonneg_right hab (abs_nonneg (r - 1)), sq_abs (r - 1)]
      change (f x * (r - 1)) ^ 2 ≤ f x ^ 2 * (r + 1) * |r - 1|
      calc
        _ = f x ^ 2 * (r - 1) ^ 2 := mul_pow _ _ _
        _ ≤ f x ^ 2 * ((r + 1) * |r - 1|) :=
          mul_le_mul_of_nonneg_left hs (sq_nonneg (f x))
        _ = _ := by ring)
  have hE : (∫ x, f x ^ 2 * ((μ.rnDeriv ν x).toReal + 1) ∂ν) =
      (∫ x, f x ^ 2 ∂μ) + ∫ x, f x ^ 2 ∂ν := by
    simp_rw [mul_add, mul_one, mul_comm (f _ ^ 2)]
    rw [integral_add hi2 hfν.integrable_sq, integral_toReal_rnDeriv_mul hac]
  have hI : (∫ x, f x * ((μ.rnDeriv ν x).toReal - 1) ∂ν) =
      (∫ x, f x ∂μ) - ∫ x, f x ∂ν := by
    simp_rw [mul_sub, mul_one, mul_comm (f _)]
    rw [integral_sub ((integrable_toReal_rnDeriv_mul_iff hac).2 hiμ) hiν,
      integral_toReal_rnDeriv_mul hac]
  have hbound := abs_integral_le_integral_abs.trans hb.2
  simpa only [Pi.mul_apply, Pi.sub_apply, hI, hE] using hbound
end MeasureTheory

namespace MeasureTheory
/-- Uniform second moments upgrade density L1 convergence to convergence of test means. -/
theorem tendsto_integral_sub_of_density_difference_and_second_moments
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ ν : ∀ i, Measure (Ω i))
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (hac : ∀ i, μ i ≪ ν i) (f : ∀ i, Ω i → ℝ)
    (hfμ : ∀ i, MemLp (f i) 2 (μ i)) (hfν : ∀ i, MemLp (f i) 2 (ν i))
    {C : ℝ}
    (hC : ∀ᶠ i in l, (∫ x, f i x ^ 2 ∂μ i) + (∫ x, f i x ^ 2 ∂ν i) ≤ C)
    (hL1 : Tendsto (fun i => ∫ x,
      |((μ i).rnDeriv (ν i) x).toReal - 1| ∂ν i) l (𝓝 0)) :
    Tendsto (fun i => (∫ x, f i x ∂μ i) - ∫ x, f i x ∂ν i) l (𝓝 0) := by
  have hroot : Tendsto (fun i => Real.sqrt (∫ x,
      |((μ i).rnDeriv (ν i) x).toReal - 1| ∂ν i)) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hL1
  apply squeeze_zero_norm' _ (by simpa using hroot.const_mul (Real.sqrt C))
  filter_upwards [hC] with i hi
  rw [Real.norm_eq_abs]
  exact (abs_integral_sub_le_sqrt_moments_mul_sqrt_density_difference
    (hac i) (hfμ i) (hfν i)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hi) (Real.sqrt_nonneg _))
end MeasureTheory

