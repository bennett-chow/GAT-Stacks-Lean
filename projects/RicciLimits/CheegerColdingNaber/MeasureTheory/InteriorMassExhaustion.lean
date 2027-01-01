/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! Full open-ball mass can be budgeted inside a strictly smaller closed ball. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace MeasureTheory

theorem exists_smaller_closedBall_compl_real_lt
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (p : Z) {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hmass : μ (ball p R) = 1) :
    ∃ t : ℝ, 0 < t ∧ t < R ∧ μ.real (closedBall p t)ᶜ < ε := by
  let r : ℕ → ℝ := fun n => R - 1 / ((n : ℝ) + 1)
  have hrlt (n : ℕ) : r n < R := by
    dsimp only [r]
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hrlim : Tendsto r atTop (𝓝 R) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hrmono : Monotone r := by
    intro m n hmn
    dsimp only [r]
    apply sub_le_sub_left
    apply one_div_le_one_div_of_le
    · positivity
    · have hh : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith
  have hUnion : (⋃ n, closedBall p (r n)) = ball p R := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact hn.trans_lt (hrlt n)
    · intro hx
      obtain ⟨n, hn⟩ := (hrlim.eventually (lt_mem_nhds hx)).exists
      exact mem_iUnion.mpr ⟨n, hn.le⟩
  have hlim : Tendsto (fun n => μ (closedBall p (r n))) atTop (𝓝 (1 : ℝ≥0∞)) := by
    have hh := tendsto_measure_iUnion_atTop (μ := μ) (s := fun n => closedBall p (r n))
      (fun m n hmn => closedBall_subset_closedBall (hrmono hmn))
    rwa [hUnion, hmass] at hh
  have hcompl : Tendsto (fun n => μ.real (closedBall p (r n))ᶜ) atTop (𝓝 (0 : ℝ)) := by
    have hm := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub hm
    simp only [ENNReal.toReal_one, sub_self] at hh
    convert hh using 1
    funext n
    rw [measureReal_compl measurableSet_closedBall]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, Function.comp_apply]
  obtain ⟨n, hn, hm⟩ := ((hrlim.eventually (lt_mem_nhds hR)).and
    (hcompl.eventually (gt_mem_nhds hε))).exists
  exact ⟨r n, hn, hrlt n, hm⟩
end MeasureTheory
