/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-! Approximation by actual distance tents and finite weighted means. -/
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal NNReal
namespace Metric

/-- A nearby center gives a positive quantitative denominator for distance tents. -/
theorem le_sum_distance_tent_of_exists_dist_le
    {X ι : Type*} [PseudoMetricSpace X] (s : Finset ι) (c : ι → X)
    {r : ℝ} (x : X) (hcover : ∃ i ∈ s, dist x (c i) ≤ r) :
    r ≤ ∑ i ∈ s, max 0 (2 * r - dist x (c i)) := by
  obtain ⟨i, hi, hdist⟩ := hcover
  apply (show r ≤ max 0 (2 * r - dist x (c i)) from
    (by linarith : r ≤ 2 * r - dist x (c i)).trans (le_max_right _ _)).trans
  exact Finset.single_le_sum (f := fun j => max 0 (2 * r - dist x (c j)))
    (fun j _ => le_max_left _ _) hi

/-- The squared error of the canonical tent-weighted average is bounded by
local squared errors on the actual balls supporting the weights. -/
theorem sq_sub_centerMass_distance_tent_le
    {X ι : Type*} [PseudoMetricSpace X] (s : Finset ι) (c : ι → X)
    {r : ℝ} (hr : 0 < r) (x : X) (hcover : ∃ i ∈ s, dist x (c i) ≤ r)
    (a : ℝ) (v : ι → ℝ) :
    (a - s.centerMass (fun i => max 0 (2 * r - dist x (c i))) v) ^ 2 ≤
      ∑ i ∈ s, (ball (c i) (2 * r)).indicator (fun _ => (a - v i) ^ 2) x := by
  classical
  let w := fun i => max 0 (2 * r - dist x (c i))
  let W := ∑ i ∈ s, w i
  have hw (i : ι) : 0 ≤ w i := le_max_left _ _
  have hW : 0 < W := hr.trans_le (le_sum_distance_tent_of_exists_dist_le s c x hcover)
  have hcent : s.centerMass w (fun i => a - v i) = a - s.centerMass w v := by
    simp only [Finset.centerMass, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    change W⁻¹ * (W * a) - W⁻¹ * (∑ i ∈ s, w i * v i) = a - W⁻¹ * ∑ i ∈ s, w i * v i
    rw [← mul_assoc, inv_mul_cancel₀ hW.ne', one_mul]
  have hj := (even_two.convexOn_pow (𝕜 := ℝ)).map_centerMass_le
    (t := s) (w := w) (p := fun i => a - v i) (fun i _ => hw i) hW
    (fun _ _ => mem_univ _)
  rw [hcent] at hj
  apply hj.trans
  change W⁻¹ * (∑ i ∈ s, w i * (a - v i) ^ 2) ≤ _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hxi : x ∈ ball (c i) (2 * r)
  · rw [indicator_of_mem hxi]
    have hwi : w i ≤ W := Finset.single_le_sum (fun j _ => hw j) hi
    have hiw : W⁻¹ * w i ≤ 1 := by
      calc W⁻¹ * w i ≤ W⁻¹ * W := mul_le_mul_of_nonneg_left hwi (inv_nonneg.mpr hW.le)
           _ = 1 := inv_mul_cancel₀ hW.ne'
    calc W⁻¹ * (w i * (a - v i) ^ 2) = (W⁻¹ * w i) * (a - v i) ^ 2 := by ring
         _ ≤ 1 * (a - v i) ^ 2 := mul_le_mul_of_nonneg_right hiw (sq_nonneg _)
         _ = _ := one_mul _
  · rw [indicator_of_notMem hxi]
    have hdist : 2 * r ≤ dist x (c i) := le_of_not_gt hxi
    have hzero : w i = 0 := max_eq_left (by linarith)
    simp only [hzero, zero_mul, mul_zero, le_refl]

/-- Distance-tent averages of finitely many values are continuous on any set
covered at the inner radius. -/
theorem continuousOn_centerMass_distance_tent
    {X ι : Type*} [PseudoMetricSpace X] (s : Finset ι) (c : ι → X)
    {r : ℝ} (hr : 0 < r) {K : Set X}
    (hcover : ∀ x ∈ K, ∃ i ∈ s, dist x (c i) ≤ r) (v : ι → ℝ) :
    ContinuousOn (fun x => s.centerMass (fun i => max 0 (2 * r - dist x (c i))) v) K := by
  intro x hx
  have hsum : ContinuousAt (fun y => ∑ i ∈ s, max 0 (2 * r - dist y (c i))) x := by
    fun_prop
  have hnum : ContinuousAt (fun y => ∑ i ∈ s, max 0 (2 * r - dist y (c i)) * v i) x := by
    fun_prop
  have hpos := hr.trans_le (le_sum_distance_tent_of_exists_dist_le s c x (hcover x hx))
  exact ((hsum.inv₀ hpos.ne').mul hnum).continuousWithinAt

/-- The actual tent average has a local squared-error bound after integration. -/
theorem setLIntegral_enorm_sub_centerMass_distance_tent_sq_le
    {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (s : Finset ι) (c : ι → X) {r : ℝ} (hr : 0 < r) {K : Set X}
    (hK : MeasurableSet K) (hcover : ∀ x ∈ K, ∃ i ∈ s, dist x (c i) ≤ r)
    {f : X → ℝ} (hf : Measurable f) (v : ι → ℝ) :
    (∫⁻ x in K, ‖f x - s.centerMass (fun i => max 0 (2 * r - dist x (c i))) v‖ₑ ^ 2 ∂μ) ≤
      ∑ i ∈ s, ∫⁻ x in ball (c i) (2 * r), ‖f x - v i‖ₑ ^ 2 ∂μ := by
  classical
  have heq (a : ℝ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  have hpoint (x : X) (hx : x ∈ K) :
      ‖f x - s.centerMass (fun i => max 0 (2 * r - dist x (c i))) v‖ₑ ^ 2 ≤
        ∑ i ∈ s, (ball (c i) (2 * r)).indicator (fun y => ‖f y - v i‖ₑ ^ 2) x := by
    rw [heq]
    have h := ENNReal.ofReal_le_ofReal (sq_sub_centerMass_distance_tent_le s c hr x
      (hcover x hx) (f x) v)
    apply h.trans_eq
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => indicator_nonneg (fun _ _ => sq_nonneg _) _)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hxi : x ∈ ball (c i) (2 * r)
    · simp only [indicator_of_mem hxi, heq]
    · simp only [indicator_of_notMem hxi, ENNReal.ofReal_zero]
  have hm (i : ι) : Measurable ((ball (c i) (2 * r)).indicator
      (fun y => ‖f y - v i‖ₑ ^ 2)) := by
    exact (((hf.sub measurable_const).enorm).pow_const 2).indicator isOpen_ball.measurableSet
  calc
    _ ≤ ∫⁻ x in K, ∑ i ∈ s, (ball (c i) (2 * r)).indicator
        (fun y => ‖f y - v i‖ₑ ^ 2) x ∂μ := setLIntegral_mono' hK hpoint
    _ ≤ ∫⁻ x, ∑ i ∈ s, (ball (c i) (2 * r)).indicator
        (fun y => ‖f y - v i‖ₑ ^ 2) x ∂μ := by
          simpa only [Measure.restrict_univ] using lintegral_mono_set (μ := μ)
            (f := fun x => ∑ i ∈ s, (ball (c i) (2 * r)).indicator
              (fun y => ‖f y - v i‖ₑ ^ 2) x) (subset_univ K)
    _ = _ := by
      rw [lintegral_finsetSum s (fun i _ => hm i)]
      apply Finset.sum_congr rfl
      intro i _
      exact lintegral_indicator isOpen_ball.measurableSet _
end Metric
