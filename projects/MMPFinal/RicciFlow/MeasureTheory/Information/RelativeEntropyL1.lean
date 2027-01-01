/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.InformationTheory.KullbackLeibler.Basic
import RicciFlow.Analysis.Integration.ProductEnergy

/-!
# Relative entropy controls the full density difference

The Hellinger integrand bound and Cauchy--Schwarz give the nonsharp
but sufficient estimate L1 <= 2 sqrt(KL) for actual probability measures.
The extended-entropy convergence theorem derives eventual finiteness;
it does not assume finiteness at every index or discard singular mass
in the part of the family used for the estimate.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace InformationTheory
/-- The squared Hellinger integrand is bounded by the relative-entropy integrand. -/
theorem sq_sqrt_sub_one_le_klFun {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x - 1) ^ 2 ≤ klFun x := by
  have hp := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (Real.sqrt_nonneg x)) (klFun_nonneg (Real.sqrt_nonneg x))
  have hid : klFun x - (Real.sqrt x - 1) ^ 2 =
      2 * Real.sqrt x * klFun (Real.sqrt x) := by
    simp only [klFun, Real.log_sqrt hx]
    nlinarith [Real.sq_sqrt hx, congrArg (fun t : ℝ => t * Real.log x) (Real.sq_sqrt hx)]
  linarith
private theorem sq_sub_one_le_entropy_product {x : ℝ} (hx : 0 ≤ x) :
    (x - 1) ^ 2 ≤ (2 * (x + 1)) * klFun x := by
  have hs := Real.sq_sqrt hx
  have hid : (x - 1) ^ 2 = (Real.sqrt x - 1) ^ 2 * (Real.sqrt x + 1) ^ 2 := by
    nlinarith [sq_nonneg (x - 1 - (Real.sqrt x - 1) * (Real.sqrt x + 1))]
  have hplus : (Real.sqrt x + 1) ^ 2 ≤ 2 * (x + 1) := by
    nlinarith [sq_nonneg (Real.sqrt x - 1)]
  calc
    _ = _ := hid
    _ ≤ klFun x * (Real.sqrt x + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right (sq_sqrt_sub_one_le_klFun hx) (sq_nonneg _)
    _ ≤ klFun x * (2 * (x + 1)) :=
      mul_le_mul_of_nonneg_left hplus (klFun_nonneg hx)
    _ = _ := mul_comm _ _
end InformationTheory

namespace InformationTheory
/-- Finite relative entropy bounds the full L1 density difference between probabilities. -/
theorem integral_abs_rnDeriv_sub_one_le_two_sqrt_klDiv
    {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hkl : klDiv μ ν ≠ ∞) :
    (∫ x, |(μ.rnDeriv ν x).toReal - 1| ∂ν) ≤
      2 * Real.sqrt (klDiv μ ν).toReal := by
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.mp hkl
  have hr : Integrable (fun x => (μ.rnDeriv ν x).toReal) ν :=
    Measure.integrable_toReal_rnDeriv
  have hk : Integrable (fun x => klFun (μ.rnDeriv ν x).toReal) ν :=
    (integrable_klFun_rnDeriv_iff hac).2 hi
  have hb := integrable_and_integral_abs_le_sqrt_mul_of_sq_le
    (hr.sub (integrable_const 1)).aestronglyMeasurable
    ((hr.add (integrable_const 1)).const_mul 2) hk
    (Eventually.of_forall fun x => mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (add_nonneg ENNReal.toReal_nonneg zero_le_one))
    (Eventually.of_forall fun x => klFun_nonneg
      (show 0 ≤ (μ.rnDeriv ν x).toReal from ENNReal.toReal_nonneg))
    (Eventually.of_forall fun x => sq_sub_one_le_entropy_product
      (show 0 ≤ (μ.rnDeriv ν x).toReal from ENNReal.toReal_nonneg))
  have hmass : (∫ x, 2 * ((μ.rnDeriv ν x).toReal + 1) ∂ν) = 4 := by
    rw [integral_const_mul, integral_add hr (integrable_const 1),
      Measure.integral_toReal_rnDeriv hac]
    norm_num
  have hK : (∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν) = (klDiv μ ν).toReal := by
    rw [integral_klFun_rnDeriv hac hi, toReal_klDiv hac hi]
  have hs : Real.sqrt 4 = 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_nonneg 4]
  simpa only [Pi.sub_apply, Pi.add_apply, hmass, hK, hs] using hb.2
end InformationTheory

namespace InformationTheory
/-- Vanishing extended relative entropy gives vanishing full L1 density difference. -/
theorem tendsto_integral_abs_rnDeriv_sub_one_of_klDiv
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ ν : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hK : Tendsto (fun i => klDiv (μ i) (ν i)) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, |((μ i).rnDeriv (ν i) x).toReal - 1| ∂ν i) l (𝓝 0) := by
  have hreal : Tendsto (fun i => (klDiv (μ i) (ν i)).toReal) l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hK
  have hroot : Tendsto (fun i => Real.sqrt (klDiv (μ i) (ν i)).toReal) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hreal
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa using hroot.const_mul 2)
  · exact Eventually.of_forall fun i => integral_nonneg fun x => abs_nonneg _
  · filter_upwards [hK.eventually_lt_const (by simp : (0 : ℝ≥0∞) < 1)] with i hi
    exact integral_abs_rnDeriv_sub_one_le_two_sqrt_klDiv (hi.trans ENNReal.one_lt_top).ne
end InformationTheory

