/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.Strata
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Topology.MetricSpace.Thickening
import HarmonicMaps.MeasureTheory.EuclideanBallPacking

/-!
# Size bounds for the ambient-rank stratum
-/

section

open Set Metric MeasureTheory
open scoped ENNReal NNReal
noncomputable section

namespace MeasureTheory

/-- Every subset of the Euclidean unit ball has ambient-dimensional mass,
identity-chart rectifiability, arbitrary-index inflated-ball packing and
open-neighborhood volume bounds with one dimension-only constant. -/
theorem exists_uniform_full_dimension_size_of_subset_unitBall (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (o : EuclideanSpace ℝ (Fin d)) (S : Set (EuclideanSpace ℝ (Fin d))),
        S ⊆ ball o 1 →
      (Measure.hausdorffMeasure (d : ℝ) : Measure (EuclideanSpace ℝ (Fin d))) S ≤
        ENNReal.ofReal C ∧
      (∃ f : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        (∀ j, ∃ L : ℝ≥0, LipschitzWith L (f j)) ∧
        (Measure.hausdorffMeasure (d : ℝ) : Measure (EuclideanSpace ℝ (Fin d)))
          (S \ ⋃ j, range (f j)) = 0) ∧
      (∀ {I : Type*} (x : I → EuclideanSpace ℝ (Fin d)) (r : I → ℝ),
        (∀ i, 0 < r i ∧ r i < 1) → (∀ i, x i ∈ S) →
        Pairwise (fun i j => Disjoint (ball (x i) (C * r i)) (ball (x j) (C * r j))) →
          ∑' i, ENNReal.ofReal (r i) ^ d ≤ ENNReal.ofReal C) ∧
      ∀ r : ℝ, 0 < r → r < 1 →
        volume (thickening r S) ≤ ENNReal.ofReal C * ENNReal.ofReal r ^ (d - d) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ)
  let H := (μ (ball (0 : E) 1)).toReal
  let V := (volume (ball (0 : E) 2)).toReal
  let C := max 1 (max ((2 : ℝ) ^ d) (max H V))
  have hC : 1 ≤ C := le_max_left _ _
  have hpow : (2 : ℝ) ^ d ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hH : H ≤ C := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hV : V ≤ C := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hμfinite : μ (ball (0 : E) 1) ≠ ∞ := measure_ball_ne_top
  have hvolfinite : volume (ball (0 : E) 2) ≠ ∞ := measure_ball_ne_top
  have hHbound : μ (ball (0 : E) 1) ≤ ENNReal.ofReal C := by
    calc
      _ = ENNReal.ofReal H := (ENNReal.ofReal_toReal hμfinite).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hH
  have hVbound : volume (ball (0 : E) 2) ≤ ENNReal.ofReal C := by
    calc
      _ = ENNReal.ofReal V := (ENNReal.ofReal_toReal hvolfinite).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hV
  refine ⟨C, hC, ?_⟩
  intro o S hS
  have hmass : μ S ≤ ENNReal.ofReal C := by
    calc
      _ ≤ μ (ball o 1) := measure_mono hS
      _ = μ (ball (0 : E) 1) := Measure.addHaar_ball_center μ o 1
      _ ≤ _ := hHbound
  have hmass' : (Measure.hausdorffMeasure (d : ℝ) : Measure E) S ≤
      ENNReal.ofReal C := by
    simpa only [μ, E, finrank_euclideanSpace_fin] using hmass
  refine ⟨hmass', ?_, ?_, ?_⟩
  · refine ⟨fun _ x => x, fun _ => ⟨1, LipschitzWith.id⟩, ?_⟩
    simp only [range_id', iUnion_const, sdiff_univ, measure_empty]
  · intro I x r hr hx hdisj
    have hp := tsum_pow_le_two_pow_of_disjoint_inflated_balls o x r
      (fun i => hS (hx i)) (fun i => (hr i).1) (fun i => (hr i).2) hC hdisj
    have hpow' : (2 : ℝ≥0∞) ^ d ≤ ENNReal.ofReal C := by
      simpa only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hpow
    exact hp.trans hpow'
  · intro r _hr hr1
    have hthick : thickening r S ⊆ ball o 2 := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
      have hyo : dist y o < 1 := hS hy
      change dist x o < 2
      exact (dist_triangle x y o).trans_lt (by linarith only [hxy, hyo, hr1])
    have hv : volume (thickening r S) ≤ ENNReal.ofReal C := by
      calc
        _ ≤ volume (ball o 2) := measure_mono hthick
        _ = volume (ball (0 : E) 2) := Measure.addHaar_ball_center volume o 2
        _ ≤ _ := hVbound
    simpa only [Nat.sub_self, pow_zero, mul_one] using hv

end MeasureTheory

end

end
