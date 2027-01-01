/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.FiniteConvergence

/-!
# Transport cost of changing finitely many atomic weights

The cost is at most the diameter times half the sum of absolute weight changes.
This retains the atom-count factor needed in quantitative rational rounding.
-/

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure
/-- On a finite space of diameter at most `D`, the transport cost is bounded
by `D` times half the sum of absolute differences of atomic masses. -/
theorem wassersteinOnePrimal_le_half_sum_abs
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype X]
    (μ ν : ProbabilityMeasure X) {D : ℝ≥0∞}
    (hD : ∀ x y : X, edist x y ≤ D) :
    wassersteinOnePrimal μ ν ≤
      D * ENNReal.ofReal ((∑ x, |(μ : Measure X).real {x} - (ν : Measure X).real {x}|) / 2) := by
  classical
  let ρ : Measure X := (μ : Measure X) ⊓ (ν : Measure X)
  let : IsFiniteMeasure ρ := isFiniteMeasure_of_le (μ : Measure X) inf_le_left
  have hρ : ρ Set.univ ≤ 1 := by
    simpa using (inf_le_left : ρ ≤ (μ : Measure X)) Set.univ
  have hmin (x : X) : ρ.real {x} =
      min ((μ : Measure X).real {x}) ((ν : Measure X).real {x}) := by
    simp [Measure.real, ρ, Measure.inf_apply_singleton, ENNReal.toReal_min]
  have habs (a b : ℝ) : |a-b| = a+b-2*min a b := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hsum : (∑ x, |(μ : Measure X).real {x} - (ν : Measure X).real {x}|) =
      2 - 2 * ρ.real Set.univ := by
    simp_rw [habs, ← hmin]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_measureReal_singleton, sum_measureReal_singleton, sum_measureReal_singleton]
    norm_num
  have heq : 1 - ρ Set.univ =
      ENNReal.ofReal ((∑ x, |(μ : Measure X).real {x} - (ν : Measure X).real {x}|) / 2) := by
    rw [hsum]
    have hr : (2 - 2 * ρ.real Set.univ) / 2 = (1 - ρ Set.univ).toReal := by
      rw [ENNReal.toReal_sub_of_le hρ (by norm_num)]
      simp only [ENNReal.toReal_one, Measure.real]
      ring
    rw [hr, ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by norm_num) tsub_le_self)]
  exact (wassersteinOnePrimal_le_of_common_submeasure μ ν ρ inf_le_left inf_le_right hD).trans_eq
    (congrArg (D * ·) heq)
end MeasureTheory.ProbabilityMeasure
