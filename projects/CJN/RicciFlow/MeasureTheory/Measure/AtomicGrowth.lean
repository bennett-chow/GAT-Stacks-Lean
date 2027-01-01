/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!+# Positive atoms obstruct positive-dimensional upper growth at all small scales

This is the measure-theoretic obstruction behind the omitted lower scale in
the supplied CJN Neck Structure Theorem 2.9(1). It does not depend on geometry,
regularity, or the existence of a neck.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal

namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- If ball mass is bounded by a constant times a positive integer power of the
radius at every sufficiently small positive radius, the center is not an atom. -/
theorem measure_singleton_eq_zero_of_ball_power_bound (μ : Measure X) (x : X)
    {k : ℕ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) (C : ℝ)
    (hbound : ∀ r : ℝ, 0 < r → r ≤ R → μ (ball x r) ≤ ENNReal.ofReal (C * r ^ k)) :
    μ {x} = 0 := by
  let r (j : ℕ) : ℝ := R / ((j : ℝ) + 1)
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hrR (j : ℕ) : r j ≤ R := by
    apply div_le_self hR.le
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hlim : Tendsto r atTop (𝓝 0) := by
    simpa [r, div_eq_mul_inv] using
      (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun j : ℕ => R * (1 / ((j : ℝ) + 1))) atTop (𝓝 (R * 0)))
  have hpow : Tendsto (fun j => ENNReal.ofReal (C * r j ^ k)) atTop (𝓝 0) := by
    simpa [zero_pow hk.ne'] using ENNReal.tendsto_ofReal
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => C) atTop (𝓝 C)).mul (hlim.pow k))
  apply le_antisymm _ bot_le
  apply ge_of_tendsto hpow
  exact Eventually.of_forall fun j =>
    (measure_mono (singleton_subset_iff.mpr (mem_ball_self (hr j)))).trans
      (hbound (r j) (hr j) (hrR j))

/-- A positive atom rules out such an upper bound, whatever the finite constant.
For a neck packing measure, the atomic contribution at a positive-radius center
therefore forces a lower admissible radius. -/
theorem not_ball_power_bound_of_atom (μ : Measure X) (x : X)
    (hx : μ {x} ≠ 0) {k : ℕ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) :
    ¬ ∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ R → μ (ball x r) ≤ ENNReal.ofReal (C * r ^ k) := by
  rintro ⟨C, hC⟩
  exact hx (measure_singleton_eq_zero_of_ball_power_bound μ x hk hR C hC)

end MeasureTheory
