/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.FiniteResolvent
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Factorial bounds for actual causal integral iterates

A nonnegative spacetime density relative to a compact time interval and an
s-finite spatial reference measure has finite mass when its spatial slice
lintegrals are uniformly bounded. For an actual bounded measurable causal
kernel, successive left-recursive integrals gain one time-order factorial.

All product integrability is derived from the input bounds. The external times
need not belong to the integration interval. No smoothness, infinite series,
or geometric heat-kernel producer is asserted in this module.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace MeasureTheory

variable {M : Type*} [MeasurableSpace M] (μ : Measure M) [SFinite μ]

/-- Actual spacetime measure for a nonnegative density relative to time and space. -/
def spacetimeMeasure (a b : ℝ) (ρ : ℝ × M → ℝ≥0) : Measure (ℝ × M) :=
  ((volume.restrict (Icc a b)).prod μ).withDensity (fun p => (ρ p : ℝ≥0∞))

theorem spacetimeMeasure_isFiniteMeasure (a b V : ℝ) (ρ : ℝ × M → ℝ≥0)
    (hρ : Measurable ρ)
    (hmass : ∀ r ∈ Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal V) :
    IsFiniteMeasure (spacetimeMeasure μ a b ρ) := by
  apply isFiniteMeasure_withDensity
  rw [lintegral_prod _ hρ.coe_nnreal_ennreal.aemeasurable]
  apply ne_of_lt
  calc
    (∫⁻ r in Icc a b, ∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤
        ∫⁻ _r in Icc a b, ENNReal.ofReal V := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact hmass r hr
    _ < ∞ := by
      simp only [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

omit [SFinite μ] in
private theorem section_mass (a b V : ℝ) (hV : 0 ≤ V) (ρ : ℝ × M → ℝ≥0)
    (hρ : Measurable ρ)
    (hmass : ∀ r ∈ Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal V)
    (r : ℝ) (hr : r ∈ Icc a b) :
    Integrable (fun z => (ρ (r, z) : ℝ)) μ ∧ (∫ z, (ρ (r, z) : ℝ) ∂μ) ≤ V := by
  have hm : Measurable (fun z => (ρ (r, z) : ℝ≥0∞)) :=
    (hρ.comp (measurable_const.prodMk measurable_id)).coe_nnreal_ennreal
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hmass r hr))
  refine ⟨by simpa using hi, ?_⟩
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmass r hr)
  rw [← integral_toReal hm.aemeasurable (Eventually.of_forall fun z => ENNReal.coe_lt_top)] at hb
  simpa [ENNReal.toReal_ofReal hV] using hb

/-- Scalar time majorants are bounded using actual density integration and the
per-time spatial mass estimate, not a totalized integral assumption. -/
private theorem time_majorant (a b V : ℝ) (hV : 0 ≤ V) (ρ : ℝ × M → ℝ≥0)
    (hρ : Measurable ρ)
    (hmass : ∀ r ∈ Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal V)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (hφpos : ∀ r, 0 ≤ φ r)
    (C : ℝ) (hφbound : ∀ r, ‖φ r‖ ≤ C) (hφint : Integrable φ volume) :
    Integrable (fun p : ℝ × M => φ p.1) (spacetimeMeasure μ a b ρ) ∧
      (∫ p, φ p.1 ∂spacetimeMeasure μ a b ρ) ≤ V * ∫ r, φ r := by
  let := spacetimeMeasure_isFiniteMeasure μ a b V ρ hρ hmass
  have hi : Integrable (fun p : ℝ × M => φ p.1) (spacetimeMeasure μ a b ρ) :=
    (integrable_const C).mono' (hφ.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => hφbound p.1)
  refine ⟨hi, ?_⟩
  have hprod : Integrable (fun p : ℝ × M => (ρ p : ℝ) * φ p.1)
      ((volume.restrict (Icc a b)).prod μ) := by
    simpa [spacetimeMeasure] using
      (integrable_withDensity_iff_integrable_smul' hρ.coe_nnreal_ennreal
        (Eventually.of_forall fun p => ENNReal.coe_lt_top)).mp hi
  rw [spacetimeMeasure, integral_withDensity_eq_integral_toReal_smul
    hρ.coe_nnreal_ennreal (Eventually.of_forall fun p => ENNReal.coe_lt_top)]
  simp only [ENNReal.coe_toReal, smul_eq_mul]
  rw [integral_prod _ hprod]
  calc
    (∫ r in Icc a b, ∫ z, (ρ (r, z) : ℝ) * φ r ∂μ) ≤
        ∫ r in Icc a b, V * φ r := by
      apply integral_mono_ae hprod.integral_prod_left (hφint.const_mul V).restrict
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (section_mass μ a b V hV ρ hρ hmass r hr).2 (hφpos r)
    _ ≤ ∫ r, V * φ r :=
      integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall fun r => mul_nonneg hV (hφpos r)) (hφint.const_mul V)
    _ = V * ∫ r, φ r := integral_const_mul V φ

/-- Causality propagates through the actual recursive integrals. No integrability
assumption is needed for this pointwise zero-integrand argument. -/
theorem leftKernelIterate_causal {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (τ : X → ℝ) (E : X → X → ℝ) (hE : ∀ x y, τ x ≤ τ y → E x y = 0)
    (n : ℕ) (x y : X) (hxy : τ x ≤ τ y) : leftKernelIterate ν E n x y = 0 := by
  induction n generalizing x y with
  | zero => exact hE x y hxy
  | succ n ih =>
    change (∫ z, E x z * leftKernelIterate ν E n z y ∂ν) = 0
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro z
    by_cases hxz : τ x ≤ τ z
    · simp [hE x z hxz]
    · have hzy : τ z ≤ τ y := (le_of_not_ge hxz).trans hxy
      simp [ih z y hzy]

/-- The actual scalar power majorant, with the causal time interval included. -/
private def intervalPower (s t : ℝ) (n : ℕ) : ℝ → ℝ := (Ioc s t).indicator (fun r => |r - s| ^ n)

private theorem intervalPower_facts (s t : ℝ) (hst : s ≤ t) (n : ℕ) :
    Measurable (intervalPower s t n) ∧
      (∀ r, 0 ≤ intervalPower s t n r) ∧
      (∀ r, ‖intervalPower s t n r‖ ≤ (t - s) ^ n) ∧
      Integrable (intervalPower s t n) volume ∧
      (∫ r, intervalPower s t n r) = (t - s) ^ (n + 1) / (n + 1) := by
  have hc : Continuous (fun r : ℝ => |r - s| ^ n) := by fun_prop
  have hm : Measurable (intervalPower s t n) := hc.measurable.indicator measurableSet_Ioc
  have hp : ∀ r, 0 ≤ intervalPower s t n r := by
    intro r
    by_cases hr : r ∈ Ioc s t
    · simp [intervalPower, hr]
    · simp [intervalPower, hr]
  have hb : ∀ r, ‖intervalPower s t n r‖ ≤ (t - s) ^ n := by
    intro r
    by_cases hr : r ∈ Ioc s t
    · simp only [intervalPower, indicator_of_mem hr, Real.norm_eq_abs, abs_pow, abs_abs]
      gcongr
      rw [abs_of_nonneg (sub_nonneg.mpr hr.1.le)]
      exact sub_le_sub_right hr.2 s
    · simp only [intervalPower, indicator_of_notMem hr, norm_zero]
      exact pow_nonneg (sub_nonneg.mpr hst) _
  have hi : Integrable (intervalPower s t n) volume := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact (hc.intervalIntegrable s t).1
  refine ⟨hm, hp, hb, hi, ?_⟩
  rw [intervalPower, integral_indicator measurableSet_Ioc]
  simpa [uIoc_of_le hst, abs_of_nonneg (sub_nonneg.mpr hst)] using
    (integral_pow_abs_sub_uIoc (a := s) (b := t) n)

/-- Factorial time-order gain for the accepted actual left integral iterates over a
genuine spacetime density with uniformly bounded spatial mass. -/
theorem leftKernelIterate_norm_le_factorial (a b V : ℝ) (hV : 0 ≤ V)
    (ρ : ℝ × M → ℝ≥0) (hρ : Measurable ρ)
    (hmass : ∀ r ∈ Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal V)
    (E : (ℝ × M) → (ℝ × M) → ℝ) (hEm : Measurable (Function.uncurry E))
    (A : ℝ) (hA : 0 ≤ A) (hEb : ∀ p q, ‖E p q‖ ≤ A)
    (hEc : ∀ p q, p.1 ≤ q.1 → E p q = 0)
    (n : ℕ) (p q : ℝ × M) (hqp : q.1 < p.1) :
    ‖leftKernelIterate (spacetimeMeasure μ a b ρ) E n p q‖ ≤
      A ^ (n + 1) * V ^ n * (p.1 - q.1) ^ n / (n.factorial : ℝ) := by
  let ν := spacetimeMeasure μ a b ρ
  let : IsFiniteMeasure ν := spacetimeMeasure_isFiniteMeasure μ a b V ρ hρ hmass
  induction n generalizing p q with
  | zero => simpa [leftKernelIterate] using hEb p q
  | succ n ih =>
    let C := A ^ (n + 2) * V ^ n / (n.factorial : ℝ)
    have hC : 0 ≤ C := by dsimp [C]; positivity
    obtain ⟨hpm, hpp, hpb, hpi, hpv⟩ := intervalPower_facts q.1 p.1 hqp.le n
    have hpν := time_majorant μ a b V hV ρ hρ hmass
      (intervalPower q.1 p.1 n) hpm hpp ((p.1 - q.1) ^ n) hpb hpi
    have hmajor : Integrable (fun z : ℝ × M => C * intervalPower q.1 p.1 n z.1) ν :=
      hpν.1.const_mul C
    obtain ⟨hm, hb⟩ := leftKernelIterate_measurable_norm_le ν E hEm A hA hEb n
    have hprod : Integrable (fun z => E p z * leftKernelIterate ν E n z q) ν := by
      have hmeas : Measurable (fun z => E p z * leftKernelIterate ν E n z q) :=
        (hEm.comp (measurable_const.prodMk measurable_id)).mul
          (hm.comp (measurable_id.prodMk measurable_const))
      apply (integrable_const (A * (A * (A * ν.real univ) ^ n))).mono'
        hmeas.aestronglyMeasurable
      exact Eventually.of_forall fun z => by
        rw [norm_mul]
        exact mul_le_mul (hEb p z) (hb z q) (norm_nonneg _) hA
    have hbnd (z : ℝ × M) : ‖E p z * leftKernelIterate ν E n z q‖ ≤
        C * intervalPower q.1 p.1 n z.1 := by
      by_cases hzq : z.1 ≤ q.1
      · have hzero := leftKernelIterate_causal ν Prod.fst E hEc n z q hzq
        simpa [hzero] using mul_nonneg hC (hpp z.1)
      by_cases hpz : p.1 ≤ z.1
      · simpa [hEc p z hpz] using mul_nonneg hC (hpp z.1)
      have hz : z.1 ∈ Ioc q.1 p.1 := ⟨lt_of_not_ge hzq, (lt_of_not_ge hpz).le⟩
      rw [norm_mul]
      calc
        ‖E p z‖ * ‖leftKernelIterate ν E n z q‖ ≤
            A * (A ^ (n + 1) * V ^ n * (z.1 - q.1) ^ n / (n.factorial : ℝ)) :=
          mul_le_mul (hEb p z) (ih z q hz.1) (norm_nonneg _) hA
        _ = C * intervalPower q.1 p.1 n z.1 := by
          simp only [C, intervalPower, indicator_of_mem hz,
            abs_of_nonneg (sub_nonneg.mpr hz.1.le)]
          ring
    change ‖∫ z, E p z * leftKernelIterate ν E n z q ∂ν‖ ≤ _
    calc
      ‖∫ z, E p z * leftKernelIterate ν E n z q ∂ν‖ ≤
          ∫ z, ‖E p z * leftKernelIterate ν E n z q‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ z, C * intervalPower q.1 p.1 n z.1 ∂ν :=
        integral_mono_ae hprod.norm hmajor (Eventually.of_forall hbnd)
      _ = C * ∫ z, intervalPower q.1 p.1 n z.1 ∂ν := integral_const_mul _ _
      _ ≤ C * (V * ∫ r, intervalPower q.1 p.1 n r) :=
        mul_le_mul_of_nonneg_left hpν.2 hC
      _ = A ^ ((n + 1) + 1) * V ^ (n + 1) * (p.1 - q.1) ^ (n + 1) /
          ((n + 1).factorial : ℝ) := by
        rw [hpv]
        simp only [C, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
        field_simp

end MeasureTheory
