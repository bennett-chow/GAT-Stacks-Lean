/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.SpecificLimits.Basic

/-! Weak limits retain full interior mass from a sharp inner-ball mass profile. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology
namespace MeasureTheory.ProbabilityMeasure

/-- Lower mass at moving centers passes to a larger closed limit ball. -/
theorem closedBall_lower_bound_of_tendsto_centers
    {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {μs : ℕ → ProbabilityMeasure Z} {μ : ProbabilityMeasure Z}
    (hμ : Tendsto μs atTop (𝓝 μ)) {ps : ℕ → Z} {p : Z}
    (hp : Tendsto ps atTop (𝓝 p)) {r R : ℝ} (hrR : r < R) {c : ℝ≥0∞}
    (hb : ∀ᶠ i in atTop, c ≤ (μs i : Measure Z) (ball (ps i) r)) :
    c ≤ (μ : Measure Z) (closedBall p R) := by
  have hnear : ∀ᶠ i in atTop, dist (ps i) p < R - r :=
    (tendsto_iff_dist_tendsto_zero.mp hp).eventually (Iio_mem_nhds (sub_pos.mpr hrR))
  have hev : ∀ᶠ i in atTop, c ≤ (μs i : Measure Z) (closedBall p R) := by
    filter_upwards [hnear, hb] with i hi hbi
    apply hbi.trans (measure_mono ?_)
    intro x hx
    have hx' : dist x (ps i) < r := hx
    change dist x p ≤ R
    have htri := dist_triangle x (ps i) p
    linarith
  calc
    c ≤ atTop.liminf (fun i => (μs i : Measure Z) (closedBall p R)) :=
      le_liminf_of_le (by isBoundedDefault) hev
    _ ≤ atTop.limsup (fun i => (μs i : Measure Z) (closedBall p R)) := liminf_le_limsup
    _ ≤ _ := limsup_measure_closed_le_of_tendsto hμ isClosed_closedBall

/-- If inner-ball lower masses tend to one as the radius approaches R, the
weak limit gives full mass to the open R-ball, even when the centers move. -/
theorem measure_ball_eq_one_of_inner_mass_profile
    {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {μs : ℕ → ProbabilityMeasure Z} {μ : ProbabilityMeasure Z}
    (hμ : Tendsto μs atTop (𝓝 μ)) {ps : ℕ → Z} {p : Z}
    (hp : Tendsto ps atTop (𝓝 p)) {R : ℝ} (hR : 0 < R)
    (c : ℝ → ℝ≥0∞) (hc : ContinuousAt c R) (hcR : c R = 1)
    (hb : ∀ r : ℝ, 0 < r → r < R →
      ∀ᶠ i in atTop, c r ≤ (μs i : Measure Z) (ball (ps i) r)) :
    (μ : Measure Z) (ball p R) = 1 := by
  apply le_antisymm prob_le_one
  let r : ℕ → ℝ := fun n => R - R / ((n : ℝ) + 2)
  have hr (n : ℕ) : 0 < r n ∧ r n < R := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hdiv : 0 < R / ((n : ℝ) + 2) := by positivity
    have hdlt : R / ((n : ℝ) + 2) < R := (div_lt_self hR (by linarith))
    exact ⟨sub_pos.mpr hdlt, sub_lt_self _ hdiv⟩
  have ht : Tendsto r atTop (𝓝 R) := by
    have hsmall : Tendsto (fun n : ℕ => R / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two,
        mul_one_div, mul_zero] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)).const_mul R
    simpa only [sub_zero] using tendsto_const_nhds.sub hsmall
  have hct : Tendsto (fun n => c (r n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, hcR] using hc.tendsto.comp ht
  apply le_of_tendsto hct
  apply Eventually.of_forall
  intro n
  have hclosed := closedBall_lower_bound_of_tendsto_centers hμ hp
    (show r n < (r n + R) / 2 by linarith [(hr n).2]) (hb (r n) (hr n).1 (hr n).2)
  exact hclosed.trans (measure_mono (closedBall_subset_ball (by linarith [(hr n).2])))

end MeasureTheory.ProbabilityMeasure
