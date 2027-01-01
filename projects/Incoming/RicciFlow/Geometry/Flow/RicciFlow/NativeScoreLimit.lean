/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeScorePair

/-! # Vanishing normalized divergence errors -/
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

/-- The source and tensor terms give the correct weight of the square root.
No common bound on the unscaled energies is needed. -/
def nativeScoreLimitContract : Prop :=
  ∀ q H A e R U : ℕ → ℝ, (∀ i, 0 < q i) →
    (∀ i, 0 ≤ H i) → (∀ i, 0 ≤ A i) →
    Tendsto (fun i => q i * H i + q i ^ 2 * A i) atTop (𝓝 0) →
    Tendsto e atTop (𝓝 0) →
    (∀ i, 0 ≤ R i ∧ R i ≤ q i * (H i + Real.sqrt (A i))) →
    (∀ i, 0 ≤ U i ∧ U i ≤ q i * (H i + Real.sqrt (A i)) + e i / 2) →
    Tendsto R atTop (𝓝 0) ∧ Tendsto U atTop (𝓝 0)

/-- Separate the two nonnegative terms before taking the square root.
This uses the given sequence throughout. -/
theorem native_score_limit : nativeScoreLimitContract := by
  intro q H A e R U hq hh ha h he hr hu
  have hp (i) := mul_nonneg (hq i).le (hh i)
  have hs (i) := mul_nonneg (sq_nonneg (q i)) (ha i)
  have h₁ : Tendsto (fun i => q i * H i) atTop (𝓝 0) :=
    squeeze_zero hp (fun i => le_add_of_nonneg_right (hs i)) h
  have h₂ : Tendsto (fun i => q i ^ 2 * A i) atTop (𝓝 0) :=
    squeeze_zero hs (fun i => le_add_of_nonneg_left (hp i)) h
  have h₃ : Tendsto (fun i => q i * (H i + Real.sqrt (A i))) atTop (𝓝 0) := by
    have ht := h₁.add h₂.sqrt
    rw [Real.sqrt_zero, add_zero] at ht
    apply ht.congr'
    filter_upwards with i
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hq i).le, mul_add]
  refine ⟨squeeze_zero (fun i => (hr i).1) (fun i => (hr i).2) h₃,
    squeeze_zero (fun i => (hu i).1) (fun i => (hu i).2) ?_⟩
  simpa only [zero_div, add_zero] using h₃.add (he.div_const 2)

end DifferentialGeometry.PDE.RicciFlow
end
