/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSamplingScale

/-! # A common shrinking width on each marked fiber -/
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

open UniformSpace

/-- Select a single vanishing tolerance for the fiber law, change of
scale and comparison with a nearby anchor. No rate on e or u is needed. -/
def nativeBandWidthContract : Prop :=
  ∀ (b C H : ℝ) (e u : ℝ → ℝ), 0 < b → 0 ≤ C → 0 ≤ H →
    Tendsto e (𝓝[>] 0) (𝓝 0) → Tendsto u (𝓝[>] 0) (𝓝 0) →
    ∃ δ : ℝ → ℝ, Tendsto δ (𝓝[>] 0) (𝓝 0) ∧ ∀ r : ℝ, 0 < r →
      0 < δ r ∧ C * r ≤ δ r ∧ b / 2 ≤ b - e r / δ r ∧ u r ≤ δ r ∧
      ∀ d : ℝ, d ≤ H * r ^ 2 → C / r * d ≤ δ r

/-- Add all four error scales and a positive radius. The fiber loss
is then at most half of the fixed band mass. -/
theorem native_band_width : nativeBandWidthContract := by
  intro b C H e u hb hC hH he hu
  let δ := fun r => r + C * r + C * H * r + |u r| + 2 * |e r| / b
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine ⟨δ, ?_, ?_⟩
  · simpa only [abs_zero, mul_zero, zero_div, add_zero] using
      ((((ht.add (ht.const_mul C)).add (ht.const_mul (C * H))).add hu.abs).add
        ((he.abs.const_mul 2).div_const b))
  intro r hr
  have hd : 0 < δ r := by unfold δ; positivity
  have h₁ : 0 ≤ C * r := by positivity
  have h₂ : 0 ≤ C * H * r := by positivity
  have h₃ : 0 ≤ 2 * |e r| / b := by positivity
  have h₄ := abs_nonneg (u r)
  refine ⟨hd, ?_, ?_, ?_, ?_⟩
  · unfold δ
    linarith
  · have hx : 2 * |e r| / b ≤ δ r := by unfold δ; linarith
    have hy : e r / δ r ≤ b / 2 := by
      rw [div_le_iff₀ hd]
      linarith [(div_le_iff₀ hb).mp hx, le_abs_self (e r)]
    linarith
  · unfold δ
    linarith [le_abs_self (u r)]
  · intro d h
    calc
      _ ≤ C / r * (H * r ^ 2) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = C * H * r := by field_simp
      _ ≤ δ r := by unfold δ; linarith

end DifferentialGeometry.PDE.RicciFlow
end
