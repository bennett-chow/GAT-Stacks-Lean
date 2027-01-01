/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.TubeEstimates
import Mathlib.MeasureTheory.Measure.Real

/-! Ball-volume lower bounds convert a quantitative stratum tube bound into a packing bound. -/

open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace Metric

/-- An indexed separated family consumes the sum of the volumes of its centered balls
inside the tube. This form keeps the original index type when representatives are moved. -/
theorem card_mul_rpow_le_of_stratum_tube {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) {U : Set X} {n k : ℕ}
    {v ε η C : ℝ} (hv : 0 < v) (hC : 0 ≤ C)
    (hT : HasQuantitativeStratumTubeBound μ U n k ε η C)
    {r : ℝ≥0} (hr : 0 < r) (hr₁ : r ≤ 1) {ι : Type*} [Fintype ι] (x : ι → X)
    (hx : ∀ j, x j ∈ quantitativeStratum k ε r X ∩ U)
    (hsep : Pairwise (fun i j => 2 * (r : ℝ) ≤ dist (x i) (x j)))
    (hmass : ∀ j, ENNReal.ofReal (v * (r : ℝ) ^ n) ≤ μ (ball (x j) r)) :
    (Fintype.card ι : ℝ) * (r : ℝ) ^ ((k : ℝ) + η) ≤ C / v := by
  classical
  have hr' : 0 < (r : ℝ) := hr
  have hd : Pairwise (fun i j => Disjoint (ball (x i) (r : ℝ)) (ball (x j) r)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro z hzi hzj
    have h₁ : dist z (x i) < r := hzi
    have h₂ : dist z (x j) < r := hzj
    linarith [dist_triangle_left (x i) (x j) z, hsep hij]
  have hsub : (⋃ i, ball (x i) (r : ℝ)) ⊆ thickening r (quantitativeStratum k ε r X ∩ U) := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact mem_thickening_iff.mpr ⟨x i, hx i, hi⟩
  have hvol : ENNReal.ofReal ((Fintype.card ι : ℝ) * (v * (r : ℝ) ^ n)) ≤
      ENNReal.ofReal C * ENNReal.ofReal ((r : ℝ) ^ ((n : ℝ) - k - η)) := by
    calc
      _ = ∑ _j : ι, ENNReal.ofReal (v * (r : ℝ) ^ n) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]; simp
      _ ≤ ∑ j : ι, μ (ball (x j) r) := Finset.sum_le_sum fun i _ => hmass i
      _ = μ (⋃ i, ball (x i) (r : ℝ)) := by rw [measure_iUnion hd (fun _ => measurableSet_ball),
          tsum_fintype]
      _ ≤ _ := (measure_mono hsub).trans (hT r hr hr₁)
  rw [← ENNReal.ofReal_mul hC, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol
  have hcancel : (r : ℝ) ^ ((n : ℝ) - k - η) * (r : ℝ) ^ ((k : ℝ) + η) = (r : ℝ) ^ n := by
    rw [← Real.rpow_add hr', show (n : ℝ) - k - η + ((k : ℝ) + η) = n by ring, Real.rpow_natCast]
  apply (le_div_iff₀ hv).mpr
  apply (mul_le_mul_iff_left₀ (pow_pos hr' n)).mp
  calc
    _ = ((Fintype.card ι : ℝ) * (v * (r : ℝ) ^ n)) * (r : ℝ) ^ ((k : ℝ) + η) := by ring
    _ ≤ (C * (r : ℝ) ^ ((n : ℝ) - k - η)) * (r : ℝ) ^ ((k : ℝ) + η) :=
      mul_le_mul_of_nonneg_right hvol (by positivity)
    _ = _ := by rw [mul_assoc, hcancel]

end Metric
