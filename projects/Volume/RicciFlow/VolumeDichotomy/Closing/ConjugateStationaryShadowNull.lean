/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryShadowMarkov
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Cubic spatial tubes have negligible fixed-pole radial shadows -/

noncomputable section
open Set Filter Metric MeasureTheory AffineMap
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy.Closing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

private theorem lateSegmentShadow_cubic_bound
    (μ : Measure E) [μ.IsAddHaarMeasure] (p : E) {L η r C : ℝ}
    (hL : 0 ≤ L) (hη : 0 < η) (hr : 0 < r)
    (step : r / (L + 1) ≤ η) (S : Set E)
    (tube : μ (thickening r S) ≤ ENNReal.ofReal (C * r ^ 3)) :
    μ (lateSegmentShadow p L η S) ≤
      ENNReal.ofReal (((η ^ Module.finrank ℝ E)⁻¹ * C * (L + 1)) * r ^ 2) := by
  have hp : 0 < r / (L + 1) := div_pos hr (by linarith)
  have cap : 0 ≤ (η ^ Module.finrank ℝ E)⁻¹ := inv_nonneg.mpr (pow_nonneg hη.le _)
  calc
    _ ≤ (ENNReal.ofReal ((η ^ Module.finrank ℝ E)⁻¹) * μ (thickening r S)) /
        ENNReal.ofReal (r / (L + 1)) :=
      lateSegmentShadow_measure_le_tube μ p hL hη hr step S
    _ ≤ (ENNReal.ofReal ((η ^ Module.finrank ℝ E)⁻¹) *
        ENNReal.ofReal (C * r ^ 3)) / ENNReal.ofReal (r / (L + 1)) :=
      ENNReal.div_le_div_right (mul_le_mul_right tube _) _
    _ = ENNReal.ofReal (((η ^ Module.finrank ℝ E)⁻¹ * (C * r ^ 3)) /
        (r / (L + 1))) := by
      rw [← ENNReal.ofReal_mul cap, ← ENNReal.ofReal_div_of_pos hp]
    _ = _ := by
      congr 1
      field_simp [hr.ne', (show L + 1 ≠ 0 by linarith),
        (pow_ne_zero _ hη.ne')]

/-- The input is the literal finite spatial tube volume and real-volume bound,
with no sign assumption on its supplied constant. The projected shadow need
not be measurable. -/
theorem lateSegmentShadow_measure_zero_of_cubic_tubes
    (μ : Measure E) [μ.IsAddHaarMeasure] (p : E) {L η C R : ℝ}
    (hL : 0 ≤ L) (hη : 0 < η) (hR : 0 < R) (S : Set E)
    (tube : ∀ r, 0 < r → r < R → μ (thickening r S) < ⊤ ∧
      μ.real (thickening r S) ≤ C * r ^ 3) :
    μ (lateSegmentShadow p L η S) = 0 := by
  let D := max C 0
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have rp (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have small : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have smallStep : Tendsto (fun n => r n / (L + 1)) atTop (𝓝 0) := by
    simpa using small.div_const (L + 1)
  let K := (η ^ Module.finrank ℝ E)⁻¹ * D * (L + 1)
  have bound : ∀ᶠ n in atTop,
      μ (lateSegmentShadow p L η S) ≤ ENNReal.ofReal (K * (r n) ^ 2) := by
    filter_upwards [small.eventually (gt_mem_nhds hR),
      smallStep.eventually (gt_mem_nhds hη)] with n hn hstep
    obtain ⟨finite, estimate⟩ := tube _ (rp n) hn
    have tubeBound : μ (thickening (r n) S) ≤ ENNReal.ofReal (D * (r n) ^ 3) := by
      rw [← ENNReal.ofReal_toReal finite.ne]
      apply ENNReal.ofReal_le_ofReal
      exact estimate.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
        (pow_nonneg (rp n).le _))
    exact lateSegmentShadow_cubic_bound μ p hL hη (rp n)
      hstep.le S tubeBound
  have limit : Tendsto (fun n => ENNReal.ofReal (K * (r n) ^ 2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((small.pow 2).const_mul K)
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds limit bound) bot_le

/-- Endpoints of segments from `p` that meet the actual deleted set. -/
def segmentShadow (p : E) (S : Set E) : Set E :=
  {q | ∃ t ∈ Icc (0 : ℝ) 1, lineMap p q t ∈ S}

/-- Every fixed regular pole has a negligible whole radial shadow. Countable
length and positive-parameter bands remove all artificial truncations. -/
theorem segmentShadow_measure_zero_of_cubic_tubes
    (μ : Measure E) [μ.IsAddHaarMeasure] {p : E} {C R : ℝ}
    (hR : 0 < R) (S : Set E) (hp : p ∉ S)
    (tube : ∀ r, 0 < r → r < R → μ (thickening r S) < ⊤ ∧
      μ.real (thickening r S) ≤ C * r ^ 3) :
    μ (segmentShadow p S) = 0 := by
  let η (n : ℕ) := 1 / ((n : ℝ) + 1)
  have ηp (n : ℕ) : 0 < η n := by dsimp [η]; positivity
  have small : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have inclusion : segmentShadow p S ⊆
      ⋃ m : ℕ, ⋃ n : ℕ, lateSegmentShadow p ((m : ℝ) + 1) (η n) S := by
    rintro q ⟨t, ht, hit⟩
    have tp : 0 < t := by
      by_contra h
      have ht0 : t = 0 := by linarith [ht.1]
      apply hp
      simpa only [ht0, lineMap_apply_zero] using hit
    obtain ⟨m, hm⟩ := exists_nat_gt (dist p q)
    have bands : ∀ᶠ n in atTop, 2 * η n < t := by
      have conv : Tendsto (fun n => 2 * η n) atTop (𝓝 0) := by
        simpa only [mul_zero] using small.const_mul 2
      exact conv.eventually (gt_mem_nhds tp)
    obtain ⟨n, hn⟩ := bands.exists
    refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨n, ?_⟩⟩
    exact ⟨by linarith [hm], t, ⟨hn.le, ht.2⟩, hit⟩
  apply measure_mono_null inclusion
  apply measure_iUnion_null_iff.mpr
  intro m
  apply measure_iUnion_null_iff.mpr
  intro n
  exact lateSegmentShadow_measure_zero_of_cubic_tubes μ p (by positivity)
    (ηp n) hR S tube

end RicciFlow.VolumeDichotomy.Closing
