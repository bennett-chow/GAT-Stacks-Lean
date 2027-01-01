/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTerminalSampling

/-! # Center and normalize a scalar against two physical rows -/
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

/-- Normalize using the fixed row, and evaluate the same function at an
arbitrary offset row. Both integrals are of genuinely integrable tests. -/
def nativeSourceOffsetContract : Prop :=
  ∀ {U : Type*} [MeasurableSpace U] (ν α : Measure U),
    IsProbabilityMeasure ν → IsProbabilityMeasure α →
    ∀ (f : U → ℝ) (N c q : ℝ), Measurable f → (∀ x, |f x| ≤ N) →
    (∫ x, f x ∂ν) = c → 0 < q →
    let X := fun x => (f x - c) / Real.sqrt q
    Integrable X ν ∧ Integrable X α ∧ (∀ x, |X x| ≤ (N + |c|) / Real.sqrt q) ∧
      (∫ x, X x ∂ν) = 0 ∧ (∫ x, X x ∂α) = ((∫ x, f x ∂α) - c) / Real.sqrt q

/-- Center only once. Changing the probability row in the integral changes
the mean by exactly the difference of the two original evaluations. -/
theorem native_source_offset : nativeSourceOffsetContract := by
  intro U _ ν α hν hα f N c q hf hb hc hq X
  have hi (μ : Measure U) [IsProbabilityMeasure μ] : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable N (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact hb x)
  have he (μ : Measure U) [IsProbabilityMeasure μ] :
      (∫ x, X x ∂μ) = ((∫ x, f x ∂μ) - c) / Real.sqrt q := by
    unfold X
    rw [integral_div, integral_sub (hi μ) (integrable_const _), integral_const,
      probReal_univ, one_smul]
  refine ⟨((hi ν).sub (integrable_const c)).div_const _,
    ((hi α).sub (integrable_const c)).div_const _, ?_, ?_, he α⟩
  · intro x
    unfold X
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hq)]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hb x) le_rfl))
      (Real.sqrt_nonneg _)
  · rw [he, hc, sub_self, zero_div]

end DifferentialGeometry.PDE.RicciFlow
end
