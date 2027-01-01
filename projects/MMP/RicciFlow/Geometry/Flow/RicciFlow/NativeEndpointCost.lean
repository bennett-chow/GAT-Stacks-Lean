/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeGaussianLift

/-! # The initial endpoint carries the excess -/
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

/-- The four contributions are the base cost, final cost, interior
cost and signed central mass. Q represents the central square. -/
def nativeProfileMajorant (L : ℕ) (R c C A x F χ θ τ Q : ℝ) : ℝ :=
  C * (6 + F + τ) + C * (nativeCappedShift L L x * (6 + (A - F) + τ)) +
    c / R * (∑ j ∈ Finset.range (L + 1), nativeCappedShift L j x * τ) +
    (A - L) / 2 * ((1 - χ) + (1 - θ) - Q)

/-- A unit tolerance on the active set suffices because the bands
have radius five. No moment estimate is used at this stage. -/
def nativeEndpointCostContract : Prop :=
  ∀ (L A x F Y w z χ θ C T Q : ℝ), 0 ≤ L → L ≤ A → F ∈ Icc 0 A →
    χ ∈ Icc 0 1 → θ ∈ Icc 0 1 → (χ ≠ 0 → |Y - F| ≤ 1) →
    w ∈ Icc 0 C → z ∈ Icc 0 (C * T) → (5 < |x| → w = 0) →
    (5 < |x - L| → z = 0) → Q ∈ Icc 0 1 → Q / 2 ≤ w →
    let U := Y - x - (A - L)
    χ * θ * U * (w - z) ≤ C * (6 + F) + C * T * (6 + (A - F)) +
      (A - L) / 2 * ((1 - χ) + (1 - θ) - Q)

private lemma active_cost {χ θ w C Y A : ℝ} (hc : χ ∈ Icc 0 1) (ht : θ ∈ Icc 0 1)
    (hw : w ∈ Icc 0 C) (ha : 0 ≤ A) (h : χ ≠ 0 → w ≠ 0 → Y ≤ A) :
    χ * θ * w * Y ≤ C * A := by
  have hp := mul_nonneg hc.1 ht.1
  have hC := hw.1.trans hw.2
  by_cases hχ : χ = 0
  · rw [hχ, zero_mul, zero_mul, zero_mul]
    exact mul_nonneg hC ha
  by_cases hw' : w = 0
  · rw [hw', mul_zero, zero_mul]
    exact mul_nonneg hC ha
  have hle := (mul_le_of_le_one_left hw.1 ((mul_le_of_le_one_left ht.1 hc.2).trans ht.2))
  exact (mul_le_mul_of_nonneg_left (h hχ hw') (mul_nonneg hp hw.1)).trans
    (mul_le_mul_of_nonneg_right (hle.trans hw.2) ha)

/-- Charge the shift only to the initial weight. The other endpoint
uses the complementary clipped distance. -/
theorem native_endpoint_cost : nativeEndpointCostContract := by
  intro L A x F Y w z χ θ C T Q _ ha hf hc ht hy hw hz h₁ h₂ hQ hq U
  have hb : χ * θ * w * (U + (A - L)) ≤ C * (6 + F) := by
    refine active_cost hc ht hw (by linarith only [hf.1]) ?_
    intro hχ hw'
    have hx := (abs_le.mp (le_of_not_gt (mt h₁ hw'))).1
    unfold U
    linarith only [hx, (abs_le.mp (hy hχ)).2]
  have he : χ * θ * z * (-U) ≤ C * T * (6 + (A - F)) := by
    refine active_cost hc ht hz (by linarith only [hf.2]) ?_
    intro hχ hz'
    have hx := (abs_le.mp (le_of_not_gt (mt h₂ hz'))).2
    unfold U
    linarith only [hx, (abs_le.mp (hy hχ)).1]
  have hmass : Q - ((1 - χ) + (1 - θ)) ≤ 2 * (χ * θ * w) := by
    have hq' := mul_le_mul_of_nonneg_left hq (mul_nonneg hc.1 ht.1)
    have hp := mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr ht.2)
    have hh := mul_nonneg (sub_nonneg.mpr hQ.2)
      (sub_nonneg.mpr ((mul_le_of_le_one_left ht.1 hc.2).trans ht.2))
    linarith only [hp, hh, hq']
  linarith only [hb, he, mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr ha)]

end DifferentialGeometry.PDE.RicciFlow
end
