/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Medians and first absolute moments on probability spaces -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace ProbabilityTheory
/-- A real median has at least half the probability on each closed side. -/
def IsMedian {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (m : ℝ) : Prop :=
  1 / 2 ≤ μ.real {x | f x ≤ m} ∧ 1 / 2 ≤ μ.real {x | m ≤ f x}

/-- Every bounded measurable real function has a median between its bounds.
No atomlessness or uniqueness of the median is required. -/
lemma exists_isMedian_of_bounded {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f)
    {L U : ℝ} (hL : ∀ x, L ≤ f x) (hU : ∀ x, f x ≤ U) :
    ∃ m ∈ Icc L U, IsMedian μ f m := by
  let c : ℝ≥0∞ := ENNReal.ofReal (1 / 2)
  let S : Set ℝ := {r | c ≤ μ {x | f x ≤ r}}
  have hc : 0 < c := by dsimp [c]; positivity
  have hUS : U ∈ S := by
    have he : {x | f x ≤ U} = univ := by ext x; simp [hU x]
    dsimp [S]
    rw [he, measure_univ]
    norm_num [c]
  have hSne : S.Nonempty := ⟨U, hUS⟩
  have hLb : ∀ r ∈ S, L ≤ r := by
    intro r hr
    by_contra hn
    have hrl : r < L := lt_of_not_ge hn
    have he : {x | f x ≤ r} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact not_le.mpr (hrl.trans_le (hL x))
    have : c ≤ 0 := by simpa [S, he] using hr
    exact hc.not_ge this
  have hSbb : BddBelow S := ⟨L, hLb⟩
  let m := sInf S
  have hmL : L ≤ m := le_csInf hSne hLb
  have hmU : m ≤ U := csInf_le hSbb hUS
  have hbelow {r : ℝ} (hr : r < m) : μ {x | f x ≤ r} < c := by
    by_contra hn
    have hrs : r ∈ S := not_lt.mp hn
    exact hr.not_ge (csInf_le hSbb hrs)
  have habove {r : ℝ} (hr : m < r) : c ≤ μ {x | f x ≤ r} := by
    obtain ⟨z, hz, hzr⟩ := exists_lt_of_csInf_lt hSne hr
    exact hz.trans (measure_mono (fun x hx => hx.trans hzr.le))
  let e : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have hepos (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have heanti : Antitone e := by
    intro i j hij
    dsimp [e]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hupper : {x | f x ≤ m} = ⋂ n : ℕ, {x | f x ≤ m + e n} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro hx n; exact hx.trans (le_add_of_nonneg_right (hepos n).le)
    · intro hx
      by_contra hn
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (lt_of_not_ge hn))
      have := hx n
      dsimp [e] at this
      linarith
  have hanti : Antitone (fun n : ℕ => {x | f x ≤ m + e n}) := by
    intro i j hij x hx
    exact hx.trans (add_le_add_right (heanti hij) m)
  have hclosed : c ≤ μ {x | f x ≤ m} := by
    rw [hupper, hanti.measure_iInter
      (fun n => (measurableSet_le hf measurable_const).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    exact le_iInf (fun n => habove (lt_add_of_pos_right m (hepos n)))
  have hlower : {x | f x < m} = ⋃ n : ℕ, {x | f x ≤ m - e n} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      exact ⟨n, by dsimp [e]; linarith⟩
    · rintro ⟨n, hn⟩
      exact hn.trans_lt (sub_lt_self m (hepos n))
  have hmono : Monotone (fun n : ℕ => {x | f x ≤ m - e n}) := by
    intro i j hij x hx
    exact hx.trans (sub_le_sub_left (heanti hij) m)
  have hopen : μ {x | f x < m} ≤ c := by
    rw [hlower, hmono.measure_iUnion]
    exact iSup_le (fun n => (hbelow (sub_lt_self m (hepos n))).le)
  have hcReal : c.toReal = 1 / 2 := by norm_num [c]
  have hc1 : 1 / 2 ≤ μ.real {x | f x ≤ m} := by
    rw [Measure.real, ← hcReal]
    exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr hclosed
  have ho1 : μ.real {x | f x < m} ≤ 1 / 2 := by
    rw [Measure.real, ← hcReal]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hopen
  refine ⟨m, ⟨hmL, hmU⟩, hc1, ?_⟩
  have he : {x | m ≤ f x} = {x | f x < m}ᶜ := by ext x; simp
  rw [he, probReal_compl_eq_one_sub (measurableSet_lt hf measurable_const)]
  linarith
end ProbabilityTheory
namespace ProbabilityTheory
private lemma integral_nonneg_of_half_mass {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {v : X → ℝ} (hv : Integrable v μ)
    {A : Set X} (hA : MeasurableSet A) (hhalf : 1 / 2 ≤ μ.real A)
    {d : ℝ} (hd : 0 ≤ d) (hlower : ∀ x, -d ≤ v x)
    (hon : ∀ x ∈ A, d ≤ v x) : 0 ≤ ∫ x, v x ∂μ := by
  have hi : Integrable (A.indicator (fun _ : X => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hA
  have hbound := integral_mono ((hi.const_mul (2 * d)).sub (integrable_const d)) hv
    (fun x => by
      change 2 * d * A.indicator (fun _ : X => (1 : ℝ)) x - d ≤ v x
      by_cases hx : x ∈ A
      · simpa only [Set.indicator_of_mem hx] using (show 2 * d * 1 - d ≤ v x by
          nlinarith [hon x hx])
      · simpa only [Set.indicator_of_notMem hx, mul_zero, zero_sub] using hlower x)
  change (∫ x, (2 * d * A.indicator (fun _ : X => (1 : ℝ)) x - d) ∂μ) ≤ _ at hbound
  rw [integral_sub (hi.const_mul (2 * d)) (integrable_const d), integral_const_mul,
    integral_indicator_const 1 hA] at hbound
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one] at hbound
  nlinarith

/-- Any median minimizes the first absolute moment, including for atomic measures. -/
lemma IsMedian.integral_abs_sub_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} {m : ℝ}
    (hm : IsMedian μ f m) (hfm : Measurable f) (hf : Integrable f μ) (a : ℝ) :
    (∫ x, |f x - m| ∂μ) ≤ ∫ x, |f x - a| ∂μ := by
  have hfi (z : ℝ) : Integrable (fun x => |f x - z|) μ :=
    (hf.sub (integrable_const z)).abs
  have hv : Integrable (fun x => |f x - a| - |f x - m|) μ := (hfi a).sub (hfi m)
  have hlow (x : X) : -|m - a| ≤ |f x - a| - |f x - m| := by
    have h := abs_sub_le (f x) a m
    rw [abs_sub_comm a m] at h
    linarith
  have hz : 0 ≤ ∫ x, (|f x - a| - |f x - m|) ∂μ := by
    rcases le_total a m with ham | hma
    · apply integral_nonneg_of_half_mass hv (measurableSet_le measurable_const hfm)
        hm.2 (abs_nonneg (m - a)) hlow
      intro x hx
      rw [abs_of_nonneg (sub_nonneg.mpr ham),
        abs_of_nonneg (sub_nonneg.mpr (ham.trans hx)),
        abs_of_nonneg (sub_nonneg.mpr hx)]
      linarith
    · apply integral_nonneg_of_half_mass hv (measurableSet_le hfm measurable_const)
        hm.1 (abs_nonneg (m - a)) hlow
      intro x hx
      rw [abs_of_nonpos (sub_nonpos.mpr hma),
        abs_of_nonpos (sub_nonpos.mpr (hx.trans hma)),
        abs_of_nonpos (sub_nonpos.mpr hx)]
      linarith
  rw [integral_sub (hfi a) (hfi m)] at hz
  linarith

/-- The distance between a median and the mean is bounded by the centered first moment. -/
lemma IsMedian.abs_sub_integral_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} {m : ℝ}
    (hm : IsMedian μ f m) (hfm : Measurable f) (hf : Integrable f μ) :
    |m - ∫ x, f x ∂μ| ≤ ∫ x, |f x - ∫ y, f y ∂μ| ∂μ := by
  have hi : (∫ x, f x - m ∂μ) = (∫ x, f x ∂μ) - m := by
    rw [integral_sub hf (integrable_const m)]
    simp
  calc
    |m - ∫ x, f x ∂μ| = |∫ x, f x - m ∂μ| := by rw [hi, abs_sub_comm]
    _ ≤ ∫ x, |f x - m| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, |f x - ∫ y, f y ∂μ| ∂μ := hm.integral_abs_sub_le hfm hf _

/-- A nonnegative variable vanishing on at least half the probability has mean
bounded by its centered first absolute moment. -/
lemma integral_le_centered_abs_of_zero_on_half {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {u : X → ℝ}
    (hu : Integrable u μ) (hu0 : ∀ x, 0 ≤ u x)
    {A : Set X} (hA : MeasurableSet A) (hhalf : 1 / 2 ≤ μ.real A)
    (hzero : ∀ x ∈ A, u x = 0) :
    (∫ x, u x ∂μ) ≤ ∫ x, |u x - ∫ y, u y ∂μ| ∂μ := by
  let b := ∫ x, u x ∂μ
  have hb : 0 ≤ b := integral_nonneg hu0
  have hi : Integrable (A.indicator (fun _ : X => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hA
  have hc : Integrable (fun x => u x - b) μ := hu.sub (integrable_const b)
  have hbound := integral_mono (hc.add (hi.const_mul (2 * b))) hc.abs (fun x => by
    change u x - b + 2 * b * A.indicator (fun _ : X => (1 : ℝ)) x ≤ |u x - b|
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx, hzero x hx, zero_sub, mul_one,
        abs_neg, abs_of_nonneg hb]
      linarith
    · simpa only [Set.indicator_of_notMem hx, mul_zero, add_zero] using le_abs_self (u x - b))
  change (∫ x, (u x - b + 2 * b * A.indicator (fun _ : X => (1 : ℝ)) x) ∂μ) ≤ _ at hbound
  rw [integral_add hc (hi.const_mul (2 * b)), integral_sub hu (integrable_const b),
    integral_const_mul, integral_indicator_const 1 hA] at hbound
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one] at hbound
  change b - b + 2 * b * μ.real A ≤ _ at hbound
  nlinarith
end ProbabilityTheory
