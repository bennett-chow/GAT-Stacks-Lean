/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Convex.FiniteWeightRounding
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real

/-!
# Rational rounding of probabilities on finite spaces

The construction produces an actual probability measure with denominator `N`.
The atom weights remain normalized and the coordinate error is at most `1/N`.
-/

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure
/-- A finite probability measure has normalized rational approximations with
coordinate error at most the reciprocal denominator. -/
theorem exists_nat_weights_approx
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    (μ : ProbabilityMeasure X) {N : ℕ} (hN : 0 < N) :
    ∃ (ν : ProbabilityMeasure X) (m : X → ℕ), (∑ x, m x) = N ∧
      (∀ x, (ν : Measure X).real {x} = (m x : ℝ) / N) ∧
      ∀ x, |(μ : Measure X).real {x} - (ν : Measure X).real {x}| ≤ 1 / N := by
  classical
  have hs : ∑ x, (μ : Measure X).real {x} = 1 := by
    rw [sum_measureReal_singleton]
    simp
  obtain ⟨m, hm, herr⟩ := Real.exists_nat_weights_approx
    (fun x => (μ : Measure X).real {x}) (fun _ => measureReal_nonneg) hs hN
  let q : Measure X := ∑ x, ENNReal.ofReal ((m x : ℝ) / N) • Measure.dirac x
  have hqsum : ∑ x, (m x : ℝ) / N = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, hm, div_self (by positivity : (N : ℝ) ≠ 0)]
  have hq : IsProbabilityMeasure q := by
    constructor
    simp only [q, Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply_of_mem,
      Set.mem_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), hqsum, ENNReal.ofReal_one]
  let ν := q.toProbabilityMeasure
  have hatom (x : X) : (ν : Measure X).real {x} = (m x : ℝ) / N := by
    simp [ν, q, measureReal_def, Measure.finsetSum_apply,
      Measure.smul_apply, Measure.dirac_apply', Pi.single_apply,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (m x : ℝ) / N)]
  exact ⟨ν, m, hm, hatom, fun x => by rw [hatom]; exact herr x⟩
end MeasureTheory.ProbabilityMeasure
