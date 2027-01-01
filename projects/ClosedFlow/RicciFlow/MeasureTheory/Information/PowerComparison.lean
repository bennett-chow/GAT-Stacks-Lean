/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Event bounds from power integral comparisons

Optimizing the power comparison gives the exact square-root logarithmic event
modulus. Zero event mass and zero comparison parameter are retained explicitly.
The measure theorem tests the actual event indicator in the actual Bochner
integral inequality. A common parameter bound transfers uniformly vanishing
event masses, even when both probability measures vary.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace Real

/-- The optimized event modulus, explicitly zero at zero reference mass. -/
def powerComparisonModulus (A m : ℝ) : ℝ :=
  if m = 0 then 0 else exp (-(max (sqrt (log (1 / m)) - sqrt A) 0) ^ 2)

/-- Zero reference mass has zero modulus. -/
@[simp] theorem powerComparisonModulus_zero (A : ℝ) : powerComparisonModulus A 0 = 0 := by
  simp [powerComparisonModulus]

/-- The event modulus is nonnegative. -/
theorem powerComparisonModulus_nonneg (A m : ℝ) : 0 ≤ powerComparisonModulus A m := by
  unfold powerComparisonModulus
  split_ifs <;> positivity

/-- The event modulus never exceeds probability mass one. -/
theorem powerComparisonModulus_le_one (A m : ℝ) : powerComparisonModulus A m ≤ 1 := by
  unfold powerComparisonModulus
  split_ifs
  · norm_num
  · exact exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

/-- Unit reference mass has unit modulus. -/
@[simp] theorem powerComparisonModulus_one (A : ℝ) : powerComparisonModulus A 1 = 1 := by
  simp [powerComparisonModulus]

/-- At zero comparison parameter the modulus is exactly the reference mass. -/
theorem powerComparisonModulus_zero_parameter {m : ℝ} (hm : 0 ≤ m) (hm1 : m ≤ 1) :
    powerComparisonModulus 0 m = m := by
  by_cases hm0 : m = 0
  · simp [hm0]
  have hmpos : 0 < m := lt_of_le_of_ne hm (fun h => hm0 h.symm)
  have hL : 0 ≤ log (1 / m) := log_nonneg ((le_div_iff₀ hmpos).2 (by simpa using hm1))
  simp only [powerComparisonModulus, ite_eq_right hm0, sqrt_zero, sub_zero,
    max_eq_left (sqrt_nonneg _), sq_sqrt hL]
  simpa only [one_div, log_inv, neg_neg] using exp_log hmpos

/-- Increasing the comparison parameter can only increase the event bound. -/
theorem powerComparisonModulus_mono_parameter {A B : ℝ} (hAB : A ≤ B) (m : ℝ) :
    powerComparisonModulus A m ≤ powerComparisonModulus B m := by
  unfold powerComparisonModulus
  split_ifs
  · rfl
  · gcongr

/-- The event bound is increasing with nonnegative reference mass. -/
theorem powerComparisonModulus_monotoneOn (A : ℝ) :
    MonotoneOn (powerComparisonModulus A) (Ici 0) := by
  intro m hm n hn hmn
  by_cases hm0 : m = 0
  · simpa only [hm0, powerComparisonModulus_zero] using powerComparisonModulus_nonneg A n
  have hmpos : 0 < m := lt_of_le_of_ne hm (fun h => hm0 h.symm)
  have hnpos : 0 < n := hmpos.trans_le hmn
  simp only [powerComparisonModulus, ite_eq_right hm0, ite_eq_right hnpos.ne']
  gcongr

/-- Exact optimization of all power bounds, including zero mass and parameter. -/
theorem le_powerComparisonModulus {A m n : ℝ} (hA : 0 ≤ A)
    (hm : 0 ≤ m) (hm1 : m ≤ 1) (hn1 : n ≤ 1)
    (hcomp : ∀ p : ℝ, 1 < p → n ≤ exp (A / (p - 1)) * m ^ (1 / p)) :
    n ≤ powerComparisonModulus A m := by
  by_cases hm0 : m = 0
  · subst m
    simpa [powerComparisonModulus] using hcomp 2 (by norm_num)
  have hmpos : 0 < m := lt_of_le_of_ne hm (fun h => hm0 h.symm)
  rw [powerComparisonModulus, ite_eq_right hm0]
  let L := log (1 / m)
  have hL : 0 ≤ L := log_nonneg ((le_div_iff₀ hmpos).2 (by simpa using hm1))
  have hlog : log m = -L := by simp [L, log_inv]
  change n ≤ exp (-(max (sqrt L - sqrt A) 0) ^ 2)
  by_cases hA0 : A = 0
  · subst A
    have hlim : Tendsto (fun p : ℝ => m ^ (1 / p)) (𝓝[>] 1) (𝓝 m) := by
      have hc : ContinuousAt (fun p : ℝ => m ^ (1 / p)) 1 :=
        (continuous_const_rpow hm0).continuousAt.comp
          (continuousAt_const.div₀ continuousAt_id one_ne_zero)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hnm : n ≤ m := ge_of_tendsto hlim (by
      filter_upwards [self_mem_nhdsWithin] with p hp
      simpa using hcomp p hp)
    simpa only [sqrt_zero, sub_zero, max_eq_left (sqrt_nonneg L), sq_sqrt hL,
      ← hlog, exp_log hmpos] using hnm
  by_cases hLA : L ≤ A
  · simpa only [max_eq_right (sub_nonpos.mpr (sqrt_le_sqrt hLA)),
      zero_pow (by decide : 2 ≠ 0), neg_zero, exp_zero] using hn1
  have hApos : 0 < A := lt_of_le_of_ne hA (fun h => hA0 h.symm)
  have hAL : A < L := lt_of_not_ge hLA
  have hsa : 0 < sqrt A := sqrt_pos.2 hApos
  have hdiff : 0 < sqrt L - sqrt A := sub_pos.mpr (sqrt_lt_sqrt hA hAL)
  let p := sqrt L / (sqrt L - sqrt A)
  have hp : 1 < p := (one_lt_div hdiff).2 (by linarith)
  have hident : A / (p - 1) + log m * (1 / p) = -(sqrt L - sqrt A) ^ 2 := by
    rw [hlog]
    have hLsq := sq_sqrt hL
    have hAsq := sq_sqrt hA
    have hsl : 0 < sqrt L := hsa.trans (sub_pos.mp hdiff)
    have hp_sub : p - 1 = sqrt A / (sqrt L - sqrt A) := by
      dsimp [p]
      field_simp
      ring
    have ha_div : A / sqrt A = sqrt A := (div_eq_iff hsa.ne').2 (by nlinarith)
    have hl_div : L / sqrt L = sqrt L := (div_eq_iff hsl.ne').2 (by nlinarith)
    rw [hp_sub]
    dsimp [p]
    rw [div_div_eq_mul_div, one_div_div]
    calc
      A * (sqrt L - sqrt A) / sqrt A + -L * ((sqrt L - sqrt A) / sqrt L) =
          (A / sqrt A) * (sqrt L - sqrt A) -
            (L / sqrt L) * (sqrt L - sqrt A) := by ring
      _ = -(sqrt L - sqrt A) ^ 2 := by rw [ha_div, hl_div]; ring
  have hb := hcomp p hp
  rw [rpow_def_of_pos hmpos, ← exp_add, hident] at hb
  simpa only [max_eq_left hdiff.le] using hb

/-- A square-root upper bound gives a simple uniform decay rate for the modulus. -/
theorem powerComparisonModulus_le_exp_mul_rpow {A m : ℝ} (hA : 0 ≤ A)
    (hm : 0 ≤ m) (hm1 : m ≤ 1) :
    powerComparisonModulus A m ≤ exp A * m ^ (1 / 2 : ℝ) := by
  by_cases hm0 : m = 0
  · simp [hm0]
  have hmpos : 0 < m := lt_of_le_of_ne hm (fun h => hm0 h.symm)
  let L := log (1 / m)
  have hL : 0 ≤ L := log_nonneg ((le_div_iff₀ hmpos).2 (by simpa using hm1))
  have hlog : log m = -L := by simp [L, log_inv]
  rw [powerComparisonModulus, ite_eq_right hm0, rpow_def_of_pos hmpos, ← exp_add]
  apply exp_le_exp.mpr
  change -(max (sqrt L - sqrt A) 0) ^ 2 ≤ A + log m * (1 / 2)
  rw [hlog]
  have hLsq := sq_sqrt hL
  have hAsq := sq_sqrt hA
  by_cases hroot : sqrt A ≤ sqrt L
  · rw [max_eq_left (sub_nonneg.mpr hroot)]
    nlinarith [sq_nonneg (sqrt L - 2 * sqrt A)]
  · rw [max_eq_right (by linarith : sqrt L - sqrt A ≤ 0)]
    have hmul := mul_nonneg (by linarith : 0 ≤ sqrt A - sqrt L)
      (add_nonneg (sqrt_nonneg A) (sqrt_nonneg L))
    nlinarith

/-- Uniformly bounded parameters preserve vanishing reference masses. -/
theorem tendsto_powerComparisonModulus_zero {ι : Type*} {l : Filter ι}
    {A m : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (hAC : ∀ i, A i ≤ C)
    (hm : ∀ i, 0 ≤ m i) (hm1 : ∀ i, m i ≤ 1) (hlim : Tendsto m l (𝓝 0)) :
    Tendsto (fun i => powerComparisonModulus (A i) (m i)) l (𝓝 0) := by
  apply squeeze_zero (fun i => powerComparisonModulus_nonneg _ _)
    (fun i => (powerComparisonModulus_mono_parameter (hAC i) (m i)).trans
      (powerComparisonModulus_le_exp_mul_rpow hC (hm i) (hm1 i)))
  simpa using tendsto_const_nhds.mul (hlim.rpow_const_nhds_zero (by norm_num : 0 < (1 / 2 : ℝ)))

end Real

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Actual probability event masses satisfy the optimized power-comparison bound. -/
theorem measureReal_le_powerComparisonModulus {A : ℝ} (hA : 0 ≤ A)
    (hcomp : ∀ p : ℝ, 1 < p → ∀ f : α → ℝ, Measurable f →
      (∀ x, 0 ≤ f x) → BddAbove (range f) →
      (∫ x, f x ∂ν) ≤ Real.exp (A / (p - 1)) * (∫ x, f x ^ p ∂μ) ^ (1 / p))
    {s : Set α} (hs : MeasurableSet s) :
    ν.real s ≤ Real.powerComparisonModulus A (μ.real s) := by
  apply Real.le_powerComparisonModulus hA measureReal_nonneg measureReal_le_one measureReal_le_one
  intro p hp
  have hf : Measurable (s.indicator (fun _ : α => (1 : ℝ))) := measurable_const.indicator hs
  have hf0 (x : α) : 0 ≤ s.indicator (fun _ : α => (1 : ℝ)) x := by
    by_cases hx : x ∈ s <;> simp [hx]
  have hfb : BddAbove (range (s.indicator (fun _ : α => (1 : ℝ)))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ s <;> simp [hx]
  have hpow : (fun x => (s.indicator (fun _ : α => (1 : ℝ)) x) ^ p) =
      s.indicator (fun _ : α => (1 : ℝ)) := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx, Real.zero_rpow (by linarith : p ≠ 0)]
  have h := hcomp p hp _ hf hf0 hfb
  simpa only [hpow, integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one] using h

/-- With zero comparison parameter, every target event mass is at most its reference mass. -/
theorem measureReal_le_of_zero_power_comparison
    (hcomp : ∀ p : ℝ, 1 < p → ∀ f : α → ℝ, Measurable f →
      (∀ x, 0 ≤ f x) → BddAbove (range f) →
      (∫ x, f x ∂ν) ≤ (∫ x, f x ^ p ∂μ) ^ (1 / p))
    {s : Set α} (hs : MeasurableSet s) : ν.real s ≤ μ.real s := by
  have h := measureReal_le_powerComparisonModulus (μ := μ) (ν := ν) (A := 0) (by norm_num)
    (by simpa using hcomp) hs
  simpa only [Real.powerComparisonModulus_zero_parameter measureReal_nonneg measureReal_le_one]
    using h

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- The event transfer is uniform for varying probability measures and bounded parameters. -/
theorem tendsto_measureReal_zero_of_power_comparison {ι : Type*} {l : Filter ι}
    (μ ν : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {A : ι → ℝ} {C : ℝ} (hA : ∀ i, 0 ≤ A i) (hAC : ∀ i, A i ≤ C) (hC : 0 ≤ C)
    (hcomp : ∀ i, ∀ p : ℝ, 1 < p → ∀ f : α → ℝ, Measurable f →
      (∀ x, 0 ≤ f x) → BddAbove (range f) →
      (∫ x, f x ∂ν i) ≤ Real.exp (A i / (p - 1)) * (∫ x, f x ^ p ∂μ i) ^ (1 / p))
    {s : ι → Set α} (hs : ∀ i, MeasurableSet (s i))
    (hlim : Tendsto (fun i => (μ i).real (s i)) l (𝓝 0)) :
    Tendsto (fun i => (ν i).real (s i)) l (𝓝 0) := by
  apply squeeze_zero (fun _ => measureReal_nonneg)
    (fun i => measureReal_le_powerComparisonModulus (hA i) (hcomp i) (hs i))
  exact Real.tendsto_powerComparisonModulus_zero hC hAC
    (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one) hlim

end MeasureTheory
