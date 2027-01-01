/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.SpecialFunctions.Subpower
import RicciFlow.MeasureTheory.Information.PowerComparison
import RicciFlow.MeasureTheory.Integral.Tail
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Subpower moments transfer vanishing expectations

The sharp moment threshold is strictly greater than twice the square root of
the uniform power-comparison parameter. Target integrability follows from a
common integrable bound for actual tail probabilities. A scalar envelope permits
dominated convergence without a countability restriction on the main index filter.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped Topology

namespace Real

private theorem powerComparisonModulus_exp_neg_add_sqrt_le {A κ L : ℝ}
    (hA : 0 ≤ A) (hκ : 0 ≤ κ) (hAL : A ≤ L) :
    powerComparisonModulus A (exp (-(L + κ * sqrt L))) ≤
      exp (sqrt A * κ - A) * exp (-L) * exp (-(κ - 2 * sqrt A) * sqrt L) := by
  have hL : 0 ≤ L := hA.trans hAL
  have hS : 0 ≤ L + κ * sqrt L := add_nonneg hL (mul_nonneg hκ (sqrt_nonneg L))
  have hroot : sqrt A ≤ sqrt (L + κ * sqrt L) :=
    sqrt_le_sqrt (hAL.trans (le_add_of_nonneg_right (mul_nonneg hκ (sqrt_nonneg L))))
  have hu : sqrt (L + κ * sqrt L) ≤ sqrt L + κ / 2 := by
    have hsqL := sq_sqrt hL
    have hsqS := sq_sqrt hS
    have hnL := sqrt_nonneg L
    have hnS := sqrt_nonneg (L + κ * sqrt L)
    nlinarith [sq_nonneg κ]
  simp only [powerComparisonModulus, exp_ne_zero, one_div, log_inv,
    log_exp, neg_neg, max_eq_left (sub_nonneg.mpr hroot)]
  rw [← exp_add, ← exp_add]
  apply exp_le_exp.mpr
  have hsqS := sq_sqrt hS
  have hsqA := sq_sqrt hA
  nlinarith [mul_le_mul_of_nonneg_left hu (sqrt_nonneg A)]

private theorem eventually_powerComparisonModulus_moment_ratio_le {A κ κ' C : ℝ}
    (hA : 0 ≤ A) (hκ' : 2 * sqrt A < κ') (hgap : κ' < κ) (hC : 0 < C) :
    ∀ᶠ r : ℝ in atTop,
      powerComparisonModulus A (C / subpowerMomentWeight κ r) ≤
        exp (sqrt A * κ' - A) * r⁻¹ * exp (-(κ' - 2 * sqrt A) * sqrt (log r)) := by
  have hκ'0 : 0 ≤ κ' := by linarith [sqrt_nonneg A]
  have hκ0 : 0 ≤ κ := hκ'0.trans hgap.le
  have hgrowth : Tendsto (fun r : ℝ => (κ - κ') * sqrt (log r)) atTop atTop :=
    (tendsto_sqrt_atTop.comp tendsto_log_atTop).const_mul_atTop (sub_pos.mpr hgap)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop A, hgrowth.eventually_ge_atTop (log C)] with r hr hAL hCG
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hw : 0 < subpowerMomentWeight κ r := subpowerMomentWeight_pos κ hr0
  have hratio : C / subpowerMomentWeight κ r ≤ exp (-(log r + κ' * sqrt (log r))) := by
    apply (log_le_log_iff (div_pos hC hw) (exp_pos _)).mp
    rw [log_div hC.ne' hw.ne', subpowerMomentWeight,
      log_mul hr0.ne' (exp_ne_zero _), log_exp, log_exp]
    have hsqrt : sqrt (log r) ≤ sqrt (log (1 + r)) :=
      sqrt_le_sqrt (log_le_log hr0 (by linarith))
    nlinarith [mul_le_mul_of_nonneg_left hsqrt hκ0]
  have hmon := powerComparisonModulus_monotoneOn A (div_nonneg hC.le hw.le)
    (exp_pos _).le hratio
  have htail := powerComparisonModulus_exp_neg_add_sqrt_le hA hκ'0 hAL
  have he : exp (-log r) = r⁻¹ := by rw [exp_neg, exp_log hr0]
  exact hmon.trans (by simpa only [he] using htail)
/-- The optimized probability comparison modulus is measurable, including at zero mass. -/
theorem measurable_powerComparisonModulus (A : ℝ) : Measurable (powerComparisonModulus A) := by
  unfold powerComparisonModulus
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

/-- A strict subpower moment gap gives one measurable integrable bound
for the event modulus. -/
theorem exists_integrable_powerComparison_subpower_bound {A κ C : ℝ}
    (hA : 0 ≤ A) (hκ : 2 * sqrt A < κ) (hC : 0 < C) :
    ∃ B : ℝ → ℝ, Measurable B ∧ (∀ r, 0 ≤ B r) ∧ Integrable B ∧
      ∀ r > 0, powerComparisonModulus A (C / subpowerMomentWeight κ r) ≤ B r := by
  obtain ⟨κ', hκ', hgap⟩ := exists_between hκ
  let c := κ' - 2 * sqrt A
  let D := exp (sqrt A * κ' - A)
  have hc : 0 < c := sub_pos.mpr hκ'
  have hD : 0 ≤ D := (exp_pos _).le
  obtain ⟨R₀, hR₀⟩ := (eventually_atTop.1
    (eventually_powerComparisonModulus_moment_ratio_le hA hκ' hgap hC))
  let R := max R₀ 1
  have hR : 1 ≤ R := le_max_right _ _
  let T : ℝ → ℝ := fun r => D * (r⁻¹ * exp (-c * sqrt (log r)))
  let B : ℝ → ℝ := fun r => (Ioc 0 R).indicator (fun _ => (1 : ℝ)) r +
    (Ioi R).indicator T r
  have hT : IntegrableOn T (Ioi R) :=
    ((integrableOn_log_subpower_tail hc).mono_set
      (fun r (hr : R < r) => hR.trans_lt hr)).const_mul D
  have hTi : Integrable ((Ioi R).indicator T) :=
    (integrable_indicator_iff measurableSet_Ioi).2 hT
  have hBi : Integrable B :=
    ((integrable_indicator_iff measurableSet_Ioc).2
      (integrableOn_const measure_Ioc_lt_top.ne :
        IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 R))).add hTi
  refine ⟨B, ?_, ?_, hBi, ?_⟩
  · exact (measurable_const.indicator measurableSet_Ioc).add
      ((show Measurable T by dsimp [T]; fun_prop).indicator measurableSet_Ioi)
  · intro r
    apply add_nonneg
    · exact indicator_nonneg (fun _ _ => zero_le_one) r
    · apply indicator_nonneg _ r
      intro x hx
      have hx0 : 0 ≤ x := by have hxR : R < x := hx; linarith [hR]
      exact mul_nonneg hD (mul_nonneg (inv_nonneg.mpr hx0) (exp_pos _).le)
  · intro r hr
    by_cases hrR : r ≤ R
    · simpa [B, hr, hrR, not_lt.mpr hrR] using powerComparisonModulus_le_one A
        (C / subpowerMomentWeight κ r)
    · have hRr : R < r := lt_of_not_ge hrR
      have hbound := hR₀ r ((le_max_left R₀ 1).trans hRr.le)
      simpa [B, T, D, c, hrR, hRr, mul_assoc] using hbound

end Real

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- The actual finite subpower moment controls reference tail probabilities. -/
theorem measureReal_gt_le_subpower_moment_div {μ : Measure α} [IsFiniteMeasure μ]
    {V : α → ℝ} {κ C r : ℝ} (hκ : 0 ≤ κ) (hV : ∀ x, 0 ≤ V x)
    (hM : Integrable (fun x => Real.subpowerMomentWeight κ (V x)) μ)
    (hC : (∫ x, Real.subpowerMomentWeight κ (V x) ∂μ) ≤ C) (hr : 0 < r) :
    μ.real {x | r < V x} ≤ C / Real.subpowerMomentWeight κ r := by
  have hwr := Real.subpowerMomentWeight_pos κ hr
  apply (le_div_iff₀ hwr).2
  calc
    μ.real {x | r < V x} * Real.subpowerMomentWeight κ r ≤
        μ.real {x | Real.subpowerMomentWeight κ r ≤ Real.subpowerMomentWeight κ (V x)} *
          Real.subpowerMomentWeight κ r := by
      apply mul_le_mul_of_nonneg_right _ hwr.le
      exact measureReal_mono (fun x hx => Real.subpowerMomentWeight_monotoneOn hκ
        hr.le (hV x) hx.le)
    _ ≤ ∫ x, Real.subpowerMomentWeight κ (V x) ∂μ := by
      simpa only [mul_comm] using mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall (fun x => Real.subpowerMomentWeight_nonneg κ (hV x))) hM
        (Real.subpowerMomentWeight κ r)
    _ ≤ C := hC

end MeasureTheory

namespace MeasureTheory

private def subpowerTransferEnvelope (A : ℝ) (B : ℝ → ℝ) (γ r : ℝ) : ℝ :=
  min (Real.powerComparisonModulus A (min 1 (max γ 0 / r))) (B r)

private theorem measurable_subpowerTransferEnvelope (A : ℝ) {B : ℝ → ℝ}
    (hB : Measurable B) (γ : ℝ) : Measurable (subpowerTransferEnvelope A B γ) := by
  exact ((Real.measurable_powerComparisonModulus A).comp (by fun_prop)).min hB

private theorem subpowerTransferEnvelope_nonneg (A : ℝ) {B : ℝ → ℝ}
    (hBn : ∀ r, 0 ≤ B r) (γ r : ℝ) : 0 ≤ subpowerTransferEnvelope A B γ r :=
  le_min (Real.powerComparisonModulus_nonneg _ _) (hBn r)

private theorem integrableOn_subpowerTransferEnvelope (A : ℝ) {B : ℝ → ℝ}
    (hB : Measurable B) (hBn : ∀ r, 0 ≤ B r) (hBi : IntegrableOn B (Ioi 0)) (γ : ℝ) :
    IntegrableOn (subpowerTransferEnvelope A B γ) (Ioi 0) := by
  apply hBi.mono' (measurable_subpowerTransferEnvelope A hB γ).aestronglyMeasurable
  exact Eventually.of_forall (fun r => by
    rw [Real.norm_eq_abs, abs_of_nonneg (subpowerTransferEnvelope_nonneg A hBn γ r)]
    exact min_le_right _ _)

private theorem tendsto_integral_subpowerTransferEnvelope {A : ℝ} (hA : 0 ≤ A)
    {B : ℝ → ℝ} (hB : Measurable B) (hBn : ∀ r, 0 ≤ B r)
    (hBi : IntegrableOn B (Ioi 0)) :
    Tendsto (fun γ : ℝ => ∫ r in Ioi 0, subpowerTransferEnvelope A B γ r) (𝓝 0) (𝓝 0) := by
  have hlim : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0),
      Tendsto (fun γ : ℝ => subpowerTransferEnvelope A B γ r) (𝓝 0) (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    have hm : Tendsto (fun γ : ℝ => min 1 (max γ 0 / r)) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun γ : ℝ => min 1 (max γ 0 / r)) := by fun_prop
      simpa using hcont.continuousAt.tendsto (x := 0)
    have hp := Real.tendsto_powerComparisonModulus_zero hA (fun _ : ℝ => le_refl A)
      (fun γ => le_min zero_le_one (div_nonneg (le_max_right _ _) hr0.le))
      (fun γ => min_le_left (1 : ℝ) (max γ 0 / r)) hm
    simpa only [subpowerTransferEnvelope, min_eq_left (hBn r)] using
      hp.min (tendsto_const_nhds (x := B r))
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 0)) B
    (Eventually.of_forall (fun γ =>
      (measurable_subpowerTransferEnvelope A hB γ).aestronglyMeasurable))
    (Eventually.of_forall (fun γ => Eventually.of_forall (fun r => by
      rw [Real.norm_eq_abs, abs_of_nonneg (subpowerTransferEnvelope_nonneg A hBn γ r)]
      exact min_le_right _ _))) hBi hlim
  simpa only [integral_zero] using h

end MeasureTheory

namespace MeasureTheory

variable {α ι Z : Type*} [MeasurableSpace α]

/-- A uniform subpower moment transfers vanishing means under the optimized event bound.
Target integrability is proved; the index filter is arbitrary. -/
theorem integrable_and_tendstoUniformly_integral_of_subpower_event_bound
    {l : Filter ι} (μ : ι → Measure α) (ν : ι → Z → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i z, IsProbabilityMeasure (ν i z)]
    {A κ C : ℝ} (hA : 0 ≤ A) (hκ : 2 * Real.sqrt A < κ)
    (hEvent : ∀ i z s, MeasurableSet s →
      (ν i z).real s ≤ Real.powerComparisonModulus A ((μ i).real s))
    {V : ι → α → ℝ} (hV : ∀ i, Measurable (V i)) (hVn : ∀ i x, 0 ≤ V i x)
    (hM : ∀ i, Integrable (fun x => Real.subpowerMomentWeight κ (V i x)) (μ i))
    (hC : ∀ i, (∫ x, Real.subpowerMomentWeight κ (V i x) ∂μ i) ≤ C)
    (hlim : Tendsto (fun i => ∫ x, V i x ∂μ i) l (𝓝 0)) :
    (∀ i z, Integrable (V i) (ν i z)) ∧
      TendstoUniformly (fun i z => ∫ x, V i x ∂ν i z) (fun _ => 0) l := by
  have hκ0 : 0 ≤ κ := by linarith [Real.sqrt_nonneg A]
  have hVi (i : ι) : Integrable (V i) (μ i) :=
    (hM i).mono_nonneg (hV i).aestronglyMeasurable
      (Eventually.of_forall (hVn i))
      (Eventually.of_forall (fun x => Real.le_subpowerMomentWeight hκ0 (hVn i x)))
  let C' := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨B, hBm, hBn, hBi, hB⟩ :=
    Real.exists_integrable_powerComparison_subpower_bound hA hκ hC'
  have htailB (i : ι) (z : Z) (r : ℝ) (hr : 0 < r) :
      (ν i z).real {x | r < V i x} ≤ B r := by
    apply (hEvent i z _ (measurableSet_lt measurable_const (hV i))).trans
    apply le_trans _ (hB r hr)
    apply Real.powerComparisonModulus_monotoneOn A measureReal_nonneg
      (div_nonneg hC'.le (Real.subpowerMomentWeight_nonneg κ hr.le))
    exact measureReal_gt_le_subpower_moment_div hκ0 (hVn i) (hM i)
      ((hC i).trans (le_max_left _ _)) hr
  have htailI (i : ι) (z : Z) :
      IntegrableOn (fun r : ℝ => (ν i z).real {x | r < V i x}) (Ioi 0) := by
    apply hBi.integrableOn.mono_nonneg (measurable_measureReal_gt _ _).aestronglyMeasurable
      (Eventually.of_forall (fun _ => measureReal_nonneg))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact htailB i z r hr
  have htarget (i : ι) (z : Z) : Integrable (V i) (ν i z) :=
    integrable_of_integrable_measureReal_gt (hV i) (hVn i) (htailI i z)
  refine ⟨htarget, ?_⟩
  have hγ (i : ι) : 0 ≤ ∫ x, V i x ∂μ i := integral_nonneg (hVn i)
  have htailE (i : ι) (z : Z) (r : ℝ) (hr : 0 < r) :
      (ν i z).real {x | r < V i x} ≤
        subpowerTransferEnvelope A B (∫ x, V i x ∂μ i) r := by
    unfold subpowerTransferEnvelope
    apply le_min _ (htailB i z r hr)
    rw [max_eq_left (hγ i)]
    apply (hEvent i z _ (measurableSet_lt measurable_const (hV i))).trans
    apply Real.powerComparisonModulus_monotoneOn A measureReal_nonneg
      (le_min zero_le_one (div_nonneg (hγ i) hr.le))
    exact le_min measureReal_le_one (measureReal_gt_le_integral_div (hVi i) (hVn i) hr)
  have hmean (i : ι) (z : Z) :
      (∫ x, V i x ∂ν i z) ≤
        ∫ r in Ioi 0, subpowerTransferEnvelope A B (∫ x, V i x ∂μ i) r := by
    rw [(htarget i z).integral_eq_integral_meas_lt (Eventually.of_forall (hVn i))]
    apply integral_mono_ae (htailI i z)
      (integrableOn_subpowerTransferEnvelope A hBm hBn hBi.integrableOn _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact htailE i z r hr
  have hH := (tendsto_integral_subpowerTransferEnvelope hA hBm hBn hBi.integrableOn).comp hlim
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [(tendsto_order.1 hH).2 ε hε] with i hi z
  have hmean0 : 0 ≤ ∫ x, V i x ∂ν i z := integral_nonneg (hVn i)
  simpa only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hmean0] using
    (hmean i z).trans_lt hi

end MeasureTheory

namespace MeasureTheory

variable {α ι Z : Type*} [MeasurableSpace α]

/-- All power integral comparisons and one uniform subpower moment transfer vanishing means.
The result is uniform in the target parameter and includes actual target integrability.
A zero moment bound is included by enlarging the bound internally to its maximum with one. -/
theorem integrable_and_tendstoUniformly_integral_of_subpower_moment
    {l : Filter ι} (μ : ι → Measure α) (ν : ι → Z → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i z, IsProbabilityMeasure (ν i z)]
    {A : ι → Z → ℝ} {A₀ κ C : ℝ} (hA : ∀ i z, 0 ≤ A i z)
    (hAA : ∀ i z, A i z ≤ A₀) (hA₀ : 0 ≤ A₀) (hκ : 2 * Real.sqrt A₀ < κ)
    (hcomp : ∀ i z, ∀ p : ℝ, 1 < p → ∀ f : α → ℝ, Measurable f →
      (∀ x, 0 ≤ f x) → BddAbove (range f) →
      (∫ x, f x ∂ν i z) ≤ Real.exp (A i z / (p - 1)) *
        (∫ x, f x ^ p ∂μ i) ^ (1 / p))
    {V : ι → α → ℝ} (hV : ∀ i, Measurable (V i)) (hVn : ∀ i x, 0 ≤ V i x)
    (hM : ∀ i, Integrable (fun x => Real.subpowerMomentWeight κ (V i x)) (μ i))
    (hC : ∀ i, (∫ x, Real.subpowerMomentWeight κ (V i x) ∂μ i) ≤ C)
    (hlim : Tendsto (fun i => ∫ x, V i x ∂μ i) l (𝓝 0)) :
    (∀ i z, Integrable (V i) (ν i z)) ∧
      TendstoUniformly (fun i z => ∫ x, V i x ∂ν i z) (fun _ => 0) l := by
  apply integrable_and_tendstoUniformly_integral_of_subpower_event_bound μ ν hA₀ hκ
    (fun i z s hs => ?_) hV hVn hM hC hlim
  exact (measureReal_le_powerComparisonModulus (hA i z) (hcomp i z) hs).trans
    (Real.powerComparisonModulus_mono_parameter (hAA i z) _)

end MeasureTheory
