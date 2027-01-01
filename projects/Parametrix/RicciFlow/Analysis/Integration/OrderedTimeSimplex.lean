/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.KernelChainProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Actual ordered-time simplex volume

Tonelli identifies the finite product integral with an iterated causal chain.
Integrating its power gives the exact time-order factorial, including n=0.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace MeasureTheory

/-- The strict scalar causal step, valued in the extended nonnegative reals. -/
def strictTimeStep (t s : ℝ) : ℝ≥0∞ := if s < t then 1 else 0

/-- The actual causal step is jointly measurable, including its diagonal. -/
theorem measurable_strictTimeStep : Measurable (Function.uncurry strictTimeStep) := by
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    measurable_const measurable_const

private theorem lintegral_time_power (s t : ℝ) (hst : s ≤ t) (n : ℕ) :
    (∫⁻ r in Ioo s t, ENNReal.ofReal ((r - s) ^ n / (n.factorial : ℝ))) =
      ENNReal.ofReal ((t - s) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  have hc : Continuous (fun r : ℝ => (r - s) ^ n / (n.factorial : ℝ)) := by fun_prop
  have hi : IntegrableOn (fun r : ℝ => (r - s) ^ n / (n.factorial : ℝ))
      (Ioo s t) volume := hc.integrableOn_Icc.mono_set (Ioo_subset_Icc_self (a := s) (b := t))
  have hn : 0 ≤ᵐ[volume.restrict (Ioo s t)] (fun r : ℝ => (r - s) ^ n / (n.factorial : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact div_nonneg (pow_nonneg (sub_pos.mpr hr.1).le _) (by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_div]
  have he : (∫ r in Ioo s t, (r - s) ^ n) = (t - s) ^ (n + 1) / (n + 1) := by
    calc
      _ = ∫ r in Ioo s t, |r - s| ^ n := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        rw [abs_of_nonneg (sub_pos.mpr hr.1).le]
      _ = ∫ r in Ioc s t, |r - s| ^ n := integral_Ioc_eq_integral_Ioo.symm
      _ = _ := by
        simpa only [uIoc_of_le hst, abs_of_nonneg (sub_nonneg.mpr hst)] using
          integral_pow_abs_sub_uIoc (a := s) (b := t) n
  rw [he]
  congr 1
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [div_div]

/-- Iterating the actual strict scalar step produces the exact factorial density. -/
theorem kernelChainDensity_strictTimeStep (n : ℕ) (t s : ℝ) :
    kernelChainDensity (fun _ => volume) (fun _ => strictTimeStep) n t s =
      if s < t then ENNReal.ofReal ((t - s) ^ n / (n.factorial : ℝ)) else 0 := by
  induction n generalizing t with
  | zero => simp [kernelChainDensity, strictTimeStep]
  | succ n ih =>
    change (∫⁻ r, strictTimeStep t r *
      kernelChainDensity (fun _ => volume) (fun _ => strictTimeStep) n r s) = _
    simp_rw [ih]
    have he : (fun r => strictTimeStep t r *
        if s < r then ENNReal.ofReal ((r - s) ^ n / (n.factorial : ℝ)) else 0) =
        (Ioo s t).indicator (fun r => ENNReal.ofReal ((r - s) ^ n / (n.factorial : ℝ))) := by
      funext r
      by_cases hrt : r < t <;> by_cases hsr : s < r <;>
        simp [strictTimeStep, hrt, hsr, Set.indicator, Set.mem_Ioo]
    rw [he, lintegral_indicator measurableSet_Ioo]
    by_cases hst : s < t
    · rw [ite_eq_left hst]
      exact lintegral_time_power s t hst.le n
    · rw [ite_eq_right hst, Ioo_eq_empty_of_le (le_of_not_gt hst)]
      simp

/-- The actual open time-order simplex, with the later endpoint inserted first. -/
def orderedTimeSimplex (n : ℕ) (s t : ℝ) : Set (Fin n → ℝ) :=
  {v | let z : Fin (n + 2) → ℝ := Fin.cons t (Fin.snoc v s)
    ∀ i : Fin (n + 1), z i.succ < z i.castSucc}

/-- The scalar chain product is exactly the indicator of strict time ordering. -/
theorem kernelChainProduct_strictTimeStep (n : ℕ) (t s : ℝ) :
    kernelChainProduct (fun _ => strictTimeStep) n t s =
      (orderedTimeSimplex n s t).indicator (fun _ => 1) := by
  funext v
  simp only [kernelChainProduct, strictTimeStep, Fintype.prod_boole]
  simp only [orderedTimeSimplex, Set.indicator, Set.mem_ofPred_eq]
  split_ifs <;> simp_all

/-- The actual strict ordered-time simplex is a measurable subset of the product. -/
theorem measurableSet_orderedTimeSimplex (n : ℕ) (s t : ℝ) :
    MeasurableSet (orderedTimeSimplex n s t) := by
  have hm := measurable_kernelChainProduct (fun _ => strictTimeStep) n
    (fun _ _ => measurable_strictTimeStep) t s
  rw [kernelChainProduct_strictTimeStep] at hm
  have he : orderedTimeSimplex n s t =
      ((orderedTimeSimplex n s t).indicator (fun _ => (1 : ℝ≥0∞))) ⁻¹' {1} := by
    ext v
    by_cases hv : v ∈ orderedTimeSimplex n s t <;> simp [hv]
  rw [he]
  exact hm (measurableSet_singleton 1)

/-- The genuine finite-product Lebesgue measure of strict time ordering has
exactly the factorial normalization; no cube-volume approximation is used. -/
theorem measure_orderedTimeSimplex (n : ℕ) {s t : ℝ} (hst : s < t) :
    (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))) (orderedTimeSimplex n s t) =
      ENNReal.ofReal ((t - s) ^ n / (n.factorial : ℝ)) := by
  have h := lintegral_kernelChainProduct (fun _ => (volume : Measure ℝ))
    (fun _ => strictTimeStep) n (fun _ _ => measurable_strictTimeStep) t s
  rw [kernelChainProduct_strictTimeStep,
    lintegral_indicator (measurableSet_orderedTimeSimplex n s t),
    lintegral_const, Measure.restrict_apply_univ, one_mul,
    kernelChainDensity_strictTimeStep, ite_eq_left hst] at h
  exact h

/-- The original positive gap along an edge of an ordered time tuple. -/
def orderedTimeGap (n : ℕ) (s t : ℝ) (v : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  let z : Fin (n + 2) → ℝ := Fin.cons t (Fin.snoc v s)
  z i.castSucc - z i.succ

/-- Strict ordering gives positive time gaps on every edge. -/
theorem orderedTimeGap_pos (n : ℕ) (s t : ℝ) (v : Fin n → ℝ)
    (hv : v ∈ orderedTimeSimplex n s t) (i : Fin (n + 1)) :
    0 < orderedTimeGap n s t v i := sub_pos.mpr (hv i)

/-- The original edge gaps telescope exactly to the external time gap. -/
theorem sum_orderedTimeGap (n : ℕ) (s t : ℝ) (v : Fin n → ℝ) :
    (∑ i : Fin (n + 1), orderedTimeGap n s t v i) = t - s := by
  let z : Fin (n + 2) → ℝ := Fin.cons t (Fin.snoc v s)
  have h1 := Fin.sum_univ_castSucc z
  have h2 := Fin.sum_univ_succ z
  have hz0 : z 0 = t := Fin.cons_zero _ _
  have hzn : z (Fin.last (n + 1)) = s := by
    change (Fin.cons t (Fin.snoc v s) : Fin (n + 2) → ℝ) (Fin.last (n + 1)) = s
    rw [Fin.cons_last, Fin.snoc_last]
  change (∑ i : Fin (n + 1), (z i.castSucc - z i.succ)) = t - s
  rw [Finset.sum_sub_distrib]
  rw [hz0] at h2
  rw [hzn] at h1
  linarith

/-- Every positive edge gap is bounded by the one external time gap. -/
theorem orderedTimeGap_le (n : ℕ) (s t : ℝ) (v : Fin n → ℝ)
    (hv : v ∈ orderedTimeSimplex n s t) (i : Fin (n + 1)) :
    orderedTimeGap n s t v i ≤ t - s := by
  rw [← sum_orderedTimeGap n s t v]
  exact Finset.single_le_sum (fun j _ => (orderedTimeGap_pos n s t v hv j).le)
    (Finset.mem_univ i)

/-- The residual powers on all edges after the first are bounded together,
with exactly n residual factors and no additional loss in time order. -/
theorem prod_orderedTimeGap_pow_le (n N : ℕ) (s t : ℝ) (v : Fin n → ℝ)
    (hv : v ∈ orderedTimeSimplex n s t) :
    (∏ i : Fin n, orderedTimeGap n s t v i.succ ^ N) ≤ (t - s) ^ (n * N) := by
  calc
    _ ≤ ∏ _i : Fin n, (t - s) ^ N := by
      apply Finset.prod_le_prod₀ (fun i _ => pow_nonneg (orderedTimeGap_pos n s t v hv i.succ).le _)
      intro i _
      exact pow_le_pow_left₀ (orderedTimeGap_pos n s t v hv i.succ).le
        (orderedTimeGap_le n s t v hv i.succ) N
    _ = _ := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm]

/-- Bounded measurable functions on the actual ordered-time simplex are
genuinely integrable, with the exact factorial volume in their norm bound. -/
theorem integrableOn_orderedTimeSimplex_and_norm_integral_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) {s t : ℝ} (hst : s < t) (f : (Fin n → ℝ) → F)
    (hf : AEStronglyMeasurable f ((Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict
      (orderedTimeSimplex n s t))) (D : ℝ)
    (hb : ∀ v ∈ orderedTimeSimplex n s t, ‖f v‖ ≤ D) :
    IntegrableOn f (orderedTimeSimplex n s t)
      (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))) ∧
    ‖∫ v in orderedTimeSimplex n s t, f v
      ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ))‖ ≤
        D * (t - s) ^ n / (n.factorial : ℝ) := by
  let μ := Measure.pi (fun _ : Fin n => (volume : Measure ℝ))
  have hvol := measure_orderedTimeSimplex n hst
  have : IsFiniteMeasure (μ.restrict (orderedTimeSimplex n s t)) :=
    isFiniteMeasure_restrict.mpr (by rw [show μ (orderedTimeSimplex n s t) =
      ENNReal.ofReal ((t - s) ^ n / (n.factorial : ℝ)) from hvol]; exact ENNReal.ofReal_ne_top)
  have hb' : ∀ᵐ v ∂μ.restrict (orderedTimeSimplex n s t), ‖f v‖ ≤ D := by
    filter_upwards [ae_restrict_mem (measurableSet_orderedTimeSimplex n s t)] with v hv
    exact hb v hv
  refine ⟨(integrable_const D).mono' hf hb', ?_⟩
  have hi := norm_integral_le_of_norm_le_const hb'
  have hr : (μ.restrict (orderedTimeSimplex n s t)).real univ =
      (t - s) ^ n / (n.factorial : ℝ) := by
    rw [Measure.real, Measure.restrict_apply_univ, hvol, ENNReal.toReal_ofReal]
    exact div_nonneg (pow_nonneg (sub_pos.mpr hst).le _) (by positivity)
  rw [hr] at hi
  simpa only [mul_div_assoc] using hi

end MeasureTheory
