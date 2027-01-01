/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTrialCeiling
import RicciFlow.Analysis.Metric.ScalarDifferenceBudget

/-! # Rescaled steps and the metric distance budget -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

/-- Compare the actual scaled displacement with the offset and
package the bound after all sample errors have been absorbed. -/
def nativeFiniteStepContract : Prop :=
  ∀ {X : Type*} [MetricSpace X] (γ : ℝ → X) (y l Λ : ℝ), y ∈ Icc 0 l →
    (∀ z ∈ Icc y l, z - y ≤ dist (γ y) (γ z) ∧ dist (γ y) (γ z) ≤ Λ * (z - y)) →
    (∀ L q : ℝ, 0 ≤ L → 0 < q → y + L * Real.sqrt q ≤ l →
      dist (γ y) (γ (y + L * Real.sqrt q)) / Real.sqrt q ∈ Icc L (Λ * L)) ∧
    ∀ (q : ℕ → ℝ) (D P c : ℝ), Tendsto q atTop (𝓝 0) → (∀ i, 0 < q i) →
      0 ≤ P → 0 ≤ c →
      (∀ R : ℝ, 8 ≤ R → ∃ C : ℝ, ∀ L : ℕ, 0 < L →
        ∀ᶠ i in atTop,
          let A := dist (γ y) (γ (y + L * Real.sqrt (q i))) / Real.sqrt (q i)
          (A - L) / 4 ≤ C * (3 * (6 + D + P) + 1) + 3 +
            c * (2 * P + 1) * ((L : ℝ) + 1) / R) →
      Metric.ScalarDifferenceBudget γ y

/-- The small losses have already been charged to the additive
constant. The outer truncation and vanishing terms may therefore
be taken to be zero, without a further choice of clocks. -/
theorem native_finite_step : nativeFiniteStepContract := by
  intro X _ γ y l Λ _ hdist
  constructor
  · intro L q hL hq hb
    have ht := Real.sqrt_pos.mpr hq
    obtain ⟨ha, hc⟩ := hdist (y + L * Real.sqrt q)
      ⟨le_add_of_nonneg_right (mul_nonneg hL ht.le), hb⟩
    rw [add_sub_cancel_left] at ha hc
    rw [mem_Icc, le_div_iff₀ ht, div_le_iff₀ ht, mul_assoc]
    exact ⟨ha, hc⟩
  intro q D P c ht hq hp hc hb
  let C := fun R : ℝ => if h : 8 ≤ R then (hb R h).choose else 0
  let a := fun R => C R * (3 * (6 + D + P) + 1) + 3
  refine ⟨q, ht, hq, fun _ _ => 0, fun _ _ => tendsto_const_nhds,
    a, c * (2 * P + 1), fun _ _ => 0, fun _ _ => 0, by positivity, ?_⟩
  intro R hR L hL K _
  filter_upwards [(hb R hR).choose_spec L hL] with i hi
  dsimp only [a, C]
  rw [dite_eq_left hR, zero_div, add_zero, zero_mul, zero_mul, add_zero]
  exact hi

end DifferentialGeometry.PDE.RicciFlow
end
