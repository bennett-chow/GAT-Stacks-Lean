/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Bounded

/-! # Pairing spatial cutoff errors with bounded space-time solutions -/

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy

/-- A bounded heat solution may multiply every cutoff error against a compactly
supported coefficient. The factor from the time projection is finite, even on an
unbounded time interval. The field only needs to be bounded on the coefficient support. -/
theorem spatial_cutoff_pairing_tendsto_zero
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {ν : Measure E} [SFinite ν]
    {u a : ℝ × E → ℝ} (ha : Continuous a) (compact : HasCompactSupport a)
    (hu : AEStronglyMeasurable u ((volume : Measure ℝ).prod ν))
    (bounded : ∃ B : ℝ, ∀ z ∈ tsupport a, ‖u z‖ ≤ B)
    {d cost : ℕ → E → ℝ} (hd : ∀ i, Measurable (d i))
    (bound : ∀ i x, ‖d i x‖ ≤ cost i x) (integrable : ∀ᶠ i in atTop, Integrable (cost i) ν)
    (small : Tendsto (fun i => ∫ x, cost i x ∂ν) atTop (𝓝 0)) :
    (∀ᶠ i in atTop, Integrable (fun z => u z * a z * d i z.2) ((volume : Measure ℝ).prod ν)) ∧
      Tendsto (fun i => ∫ z, u z * a z * d i z.2 ∂(volume : Measure ℝ).prod ν) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := bounded
  obtain ⟨A,hA⟩ := compact.isCompact.exists_bound_of_continuousOn ha.continuousOn
  let T := Prod.fst '' tsupport a
  have ct : IsCompact T := compact.isCompact.image continuous_fst
  let D := max B 0 * max A 0
  let clock := T.indicator (fun _ => D)
  have ci : Integrable clock := (integrableOn_const ct.measure_lt_top.ne).integrable_indicator
    ct.measurableSet
  have nonneg i x := (norm_nonneg _).trans (bound i x)
  have major (i : ℕ) (z : ℝ × E) :
      ‖u z * a z * d i z.2‖ ≤ clock z.1 * cost i z.2 := by
    by_cases hz : z ∈ tsupport a
    · rw [show clock z.1 = D from indicator_of_mem (mem_image_of_mem _ hz) _]
      simp only [norm_mul]
      exact mul_le_mul (mul_le_mul ((hB _ hz).trans (le_max_left ..))
        ((hA _ hz).trans (le_max_left ..)) (norm_nonneg _) (le_max_right ..))
        (bound _ _) (norm_nonneg _) (mul_nonneg (le_max_right ..) (le_max_right ..))
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, zero_mul, norm_zero]
      apply mul_nonneg _ (nonneg _ _)
      by_cases ht : z.1 ∈ T
      · simpa only [clock,indicator_of_mem ht] using
          mul_nonneg (le_max_right B 0) (le_max_right A 0)
      · simp only [clock,indicator_of_notMem ht,le_refl]
  constructor
  · filter_upwards [integrable] with i hi
    exact (ci.mul_prod hi).mono' ((hu.mul ha.aestronglyMeasurable).mul
      ((hd i).comp measurable_snd).aestronglyMeasurable) (Eventually.of_forall (major i))
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
      (show Tendsto (fun i => (∫ t, clock t) * ∫ x, cost i x ∂ν) atTop (𝓝 0) by
        simpa using small.const_mul (∫ t, clock t))
    filter_upwards [integrable] with i hi
    rw [← integral_prod_mul]
    exact norm_integral_le_of_norm_le (ci.mul_prod hi) (Eventually.of_forall (major i))

end RicciFlow.VolumeDichotomy
