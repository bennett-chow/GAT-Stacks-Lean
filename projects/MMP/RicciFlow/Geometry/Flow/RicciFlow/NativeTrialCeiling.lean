/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSliceBudget

/-! # Uniform ceilings and the proper comparison lag -/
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

/-- Reconcile the real Fisher normalization and the complex trace
normalization before choosing a proper comparison time. -/
def nativeTrialCeilingContract (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    : Prop :=
  let n : ℝ := Module.finrank ℂ E
  let m : ℝ := Module.finrank ℝ E
  ∀ (a s T B : ℝ), a < s → s < T → 0 ≤ B →
    let q := T - s
    m / 2 = n ∧ n + B * q ≤ n + B * (T - a) ∧
    2 * n + 1 + B * q ≤ 2 * n + 1 + B * (T - a) ∧
    ∀ b ∈ Ioo s T, |(b - s) / q| ≤ 1 ∧ (b - s) / q * q = b - s

/-- The dimension factor and the two uniform bounds are independent
of the late time. Its lag ratio is taken on the same proper interval. -/
theorem native_trial_ceiling (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    : nativeTrialCeilingContract E := by
  unfold nativeTrialCeilingContract
  intro n m a s T B has hst hb q
  have he : m / 2 = n := by
    unfold m n
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex]
    push_cast
    ring
  have hq : 0 < q := sub_pos.mpr hst
  have hle : B * q ≤ B * (T - a) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left has.le T) hb
  refine ⟨he, add_le_add le_rfl hle, add_le_add le_rfl hle, ?_⟩
  intro b h
  have hp : 0 ≤ b - s := sub_nonneg.mpr h.1.le
  rw [abs_of_nonneg (div_nonneg hp hq.le)]
  exact ⟨(div_le_one hq).mpr (sub_le_sub_right h.2.le s), div_mul_cancel₀ _ hq.ne'⟩

end DifferentialGeometry.PDE.RicciFlow
end
