/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Integrating bounds on metric annuli

Open balls with consecutive integer radii give a countable cover by annuli.
The zeroth annulus includes the center, including when the measure is Dirac.
-/

namespace MeasureTheory

open Set Metric
open scoped ENNReal

/-- A bound on each unit annulus gives an integral bound in terms of the tail
measure outside its inner ball. No measurability of the integrand is needed. -/
theorem lintegral_le_tsum_annular_bound {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) (z : X) (f : X → ℝ≥0∞) (B : ℕ → ℝ≥0∞)
    (hB : ∀ j : ℕ, ∀ x ∈ ball z (j + 1) \ ball z j, f x ≤ B j) :
    (∫⁻ x, f x ∂μ) ≤ ∑' j : ℕ, B j * μ (ball z j)ᶜ := by
  have hcover : (⋃ j : ℕ, ball z (j + 1) \ ball z j) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    refine ⟨⌊dist x z⌋₊, ?_, ?_⟩
    · exact Nat.lt_floor_add_one (dist x z)
    · exact not_lt.mpr (Nat.floor_le (dist_nonneg : 0 ≤ dist x z))
  calc
    (∫⁻ x, f x ∂μ) = ∫⁻ x in ⋃ j : ℕ, ball z (j + 1) \ ball z j, f x ∂μ := by
      rw [hcover, Measure.restrict_univ]
    _ ≤ ∑' j : ℕ, ∫⁻ x in ball z (j + 1) \ ball z j, f x ∂μ :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' j : ℕ, B j * μ (ball z j)ᶜ := by
      apply ENNReal.tsum_le_tsum
      intro j
      calc
        _ ≤ ∫⁻ _x in ball z (j + 1) \ ball z j, B j ∂μ :=
          setLIntegral_mono measurable_const (hB j)
        _ = B j * μ (ball z (j + 1) \ ball z j) := setLIntegral_const _ _
        _ ≤ B j * μ (ball z j)ᶜ :=
          mul_le_mul_right (measure_mono (sdiff_subset_compl _ _)) _

end MeasureTheory
