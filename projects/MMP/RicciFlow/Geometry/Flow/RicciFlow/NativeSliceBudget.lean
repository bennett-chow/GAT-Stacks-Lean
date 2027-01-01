/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowPrice

/-! # Choose truncation and tolerance in the fixed order -/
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

/-- First make the truncation large for the loss coefficient. Then
the product tolerance can depend on the entire derivative scale. -/
def nativeSliceBudgetContract : Prop :=
  ∀ C H P W d : ℝ, 1 ≤ C → 0 ≤ H → 0 ≤ P → 0 ≤ W →
    ∃ K A δ : ℝ, 0 < K ∧ C ≤ A ∧ d ≤ A ∧ W ≤ A ∧ 2 * K ≤ A ∧ 0 < δ ∧
      C * (3 * W ^ 2 / (4 * K)) ≤ 1 ∧ 12 * A ^ 2 * δ ≤ 1 ∧
      ∀ l u v : ℝ, l ∈ Icc 0 H → u ≤ δ → v ≤ P / (2 * K) → l * (u + v) ≤ 2

/-- There is no smallness condition on a product of the truncation
and a time-dependent error until after the truncation has been fixed. -/
theorem native_slice_budget : nativeSliceBudgetContract := by
  intro C H P W d hC hH hP hW
  have hc := zero_le_one.trans hC
  let K := 1 + C * (3 * W ^ 2) + H * P
  have hk : 0 < K := by unfold K; positivity
  let A := max (max C d) (max W (2 * K))
  let M := 1 + H + 12 * A ^ 2
  have hm : 0 < M := by unfold M; positivity
  refine ⟨K, A, 1 / M, hk, (le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _), by positivity, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 4 * K)]
    unfold K
    linarith only [mul_nonneg hc (show 0 ≤ 3 * W ^ 2 by positivity), mul_nonneg hH hP]
  · rw [← mul_div_assoc, div_le_iff₀ hm]
    unfold M
    linarith only [hH]
  intro l u v hl hu hv
  have h₁ : l * u ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hu hl.1).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hm]
    unfold M
    linarith only [hl.2, sq_nonneg A]
  have h₂ : l * v ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hv hl.1).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2 * K)]
    unfold K
    linarith only [mul_le_mul_of_nonneg_right hl.2 hP, mul_nonneg hH hP,
      mul_nonneg hc (show 0 ≤ 3 * W ^ 2 by positivity)]
  linarith only [h₁, h₂]

end DifferentialGeometry.PDE.RicciFlow
end
