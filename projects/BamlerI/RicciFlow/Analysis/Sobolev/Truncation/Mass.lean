/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.Truncation.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-! # Telescoping mass bounds for dyadic level truncations -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace RicciFlow.Analysis.Sobolev

/-- A dyadic truncation costs at most one third of the increase in clipped
squared mass. This telescopes without any differentiability assumption. -/
theorem levelTruncation_sq_le_mass_increment {a t : ℝ} (ha : 0 ≤ a) :
    3 * levelTruncation a (2 * a) t ^ 2 ≤
      min (max t 0) (2 * a) ^ 2 - min (max t 0) a ^ 2 := by
  by_cases ht : t ≤ a
  · rw [(levelTruncation_plateaus (by linarith : a ≤ 2 * a) t).1 ht]
    have hm : max t 0 ≤ a := max_le ht ha
    simp only [min_eq_left hm, min_eq_left (by linarith : max t 0 ≤ 2 * a),
      zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_self, le_refl]
  · have hta : a < t := lt_of_not_ge ht
    have ht0 : 0 ≤ t := ha.trans hta.le
    by_cases hb : t ≤ 2 * a
    · simp only [levelTruncation, max_eq_left (sub_nonneg.mpr hta.le),
        min_eq_left (by linarith : t - a ≤ 2 * a - a), max_eq_left ht0,
        min_eq_left hb, min_eq_right hta.le]
      nlinarith [mul_nonneg (sub_nonneg.mpr hta.le) (sub_nonneg.mpr hb)]
    · have hbt : 2 * a ≤ t := (lt_of_not_ge hb).le
      rw [(levelTruncation_plateaus (by linarith : a ≤ 2 * a) t).2 hbt]
      simp only [max_eq_left ht0, min_eq_right hbt, min_eq_right hta.le]
      nlinarith

/-- Every finite initial block of the geometric level sequence has total
truncation mass at most one third of the squared positive part. The starting
scale is arbitrary, so this also applies to any finite integer block. -/
theorem sum_dyadic_levelTruncation_sq_le {a : ℝ} (ha : 0 ≤ a) (t : ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N,
      levelTruncation (a * 2 ^ k) (a * 2 ^ (k + 1)) t ^ 2) ≤ max t 0 ^ 2 / 3 := by
  let F : ℕ → ℝ := fun k => min (max t 0) (a * 2 ^ k) ^ 2
  have hstep (k : ℕ) :
      3 * levelTruncation (a * 2 ^ k) (a * 2 ^ (k + 1)) t ^ 2 ≤ F (k + 1) - F k := by
    have he : a * 2 ^ (k + 1) = 2 * (a * 2 ^ k) := by rw [pow_succ]; ring
    simpa only [F, he] using
      (levelTruncation_sq_le_mass_increment (t := t)
        (mul_nonneg ha (by positivity : 0 ≤ (2 : ℝ) ^ k)))
  have hs := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range N) => hstep k)
  rw [← Finset.mul_sum, Finset.sum_range_sub] at hs
  have hlo : 0 ≤ F 0 := sq_nonneg _
  have hnonneg : 0 ≤ min (max t 0) (a * 2 ^ N) :=
    le_min (le_max_right _ _) (mul_nonneg ha (by positivity))
  have hupper : min (max t 0) (a * 2 ^ N) ≤ max t 0 := min_le_left _ _
  have hsq : F N ≤ max t 0 ^ 2 := sq_le_sq₀ hnonneg (le_max_right _ _) |>.2 hupper
  linarith

/-- Square-integrability is preserved by level truncations above a nonnegative
lower level, for an arbitrary measure. -/
theorem integrable_sq_levelTruncation {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hm : Measurable f)
    (hi : Integrable (fun x => f x ^ 2) μ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Integrable (fun x => levelTruncation a b (f x) ^ 2) μ := by
  have hmeas := ((lipschitzWith_levelTruncation a b).continuous.measurable.comp hm).pow_const 2
  apply hi.mono' hmeas.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  have hlo := (levelTruncation_bounds hab (f x)).1
  have hhi : levelTruncation a b (f x) ≤ |f x| := by
    apply (min_le_left _ _).trans
    apply max_le
    · exact (sub_le_self _ ha).trans (le_abs_self _)
    · exact abs_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hsq := (sq_le_sq₀ hlo (abs_nonneg (f x))).2 hhi
  rw [sq_abs] at hsq
  exact hsq

/-- The finite dyadic mass sum is bounded using the original squared mass;
no ambient finite-volume or boundedness assumption is needed. -/
theorem sum_integral_dyadic_levelTruncation_sq_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hm : Measurable f)
    (hi : Integrable (fun x => f x ^ 2) μ) {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    (∑ k ∈ Finset.range N, ∫ x,
      levelTruncation (a * 2 ^ k) (a * 2 ^ (k + 1)) (f x) ^ 2 ∂μ) ≤
      (∫ x, f x ^ 2 ∂μ) / 3 := by
  have hi' (k : ℕ) : Integrable
      (fun x => levelTruncation (a * 2 ^ k) (a * 2 ^ (k + 1)) (f x) ^ 2) μ := by
    apply integrable_sq_levelTruncation hm hi (mul_nonneg ha (by positivity))
    apply mul_le_mul_of_nonneg_left _ ha
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ k)
  rw [← integral_finsetSum _ (fun k _ => hi' k)]
  have h := integral_mono_ae (integrable_finsetSum _ (fun k _ => hi' k)) (hi.div_const 3)
    (Filter.Eventually.of_forall fun x => by
      have hs := sum_dyadic_levelTruncation_sq_le ha (f x) N
      have hpos : max (f x) 0 ≤ |f x| := max_le (le_abs_self _) (abs_nonneg _)
      have hsq := (sq_le_sq₀ (le_max_right (f x) 0) (abs_nonneg (f x))).2 hpos
      rw [sq_abs] at hsq
      exact hs.trans (div_le_div_of_nonneg_right hsq (by norm_num)))
  simpa only [integral_div] using h

/-- The upper plateau controls the actual strict-superlevel volume. Finiteness
of that volume and integrability of the clipped squared mass are explicit. -/
theorem superlevel_mass_le_integral_levelTruncation_sq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hm : Measurable f) {a b : ℝ} (hab : a ≤ b)
    (hfinite : μ {x | b < f x} ≠ ⊤)
    (hi : Integrable (fun x => levelTruncation a b (f x) ^ 2) μ) :
    (b - a) ^ 2 * μ.real {x | b < f x} ≤
      ∫ x, levelTruncation a b (f x) ^ 2 ∂μ := by
  have hset : MeasurableSet {x | b < f x} := measurableSet_lt measurable_const hm
  have hconst : IntegrableOn (fun _ : X => (b - a) ^ 2) {x | b < f x} μ :=
    integrableOn_const hfinite
  calc
    _ = ∫ _ in {x | b < f x}, (b - a) ^ 2 ∂μ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in {x | b < f x}, levelTruncation a b (f x) ^ 2 ∂μ := by
      apply integral_mono_ae hconst hi.integrableOn
      filter_upwards [ae_restrict_mem hset] with x hx
      rw [(levelTruncation_plateaus hab (f x)).2 hx.le]
    _ ≤ _ := setIntegral_le_integral hi
      (Filter.Eventually.of_forall fun x => sq_nonneg (levelTruncation a b (f x)))

end RicciFlow.Analysis.Sobolev
