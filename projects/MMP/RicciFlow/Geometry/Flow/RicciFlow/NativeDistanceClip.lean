/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDistanceCompletion

/-! # Uniform costs of the two clipped distance tests -/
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

/-- Both shifted costs are bounded by the same constant. The
pointwise cap applies everywhere for the comparison on later rows. -/
def nativeDistanceClipContract : Prop :=
  ∀ {U : Type*} [MeasurableSpace U] (ν η : Measure U),
    IsProbabilityMeasure ν → IsProbabilityMeasure η →
    ∀ (q C a : ℝ) (f h : U → ℝ),
      0 < q → 0 ≤ a → Measurable f → (∀ x, 0 ≤ f x) →
      Integrable f ν → Integrable h η → (∀ᵐ x ∂η, 0 ≤ h x ∧ a ≤ f x + h x) →
      (∫ x, f x ∂ν) ≤ C * Real.sqrt q → (∫ x, h x ∂η) ≤ C * Real.sqrt q →
        let A := a / Real.sqrt q
        let F := fun x => min (f x / Real.sqrt q) A
        Measurable F ∧ (∀ x, F x ∈ Icc 0 A) ∧
        (∀ᵐ x ∂η, A - F x ≤ h x / Real.sqrt q) ∧
        Integrable F ν ∧ Integrable (fun x => A - F x) η ∧
        (∫ x, F x ∂ν) ≤ C ∧ (∫ x, A - F x ∂η) ≤ C

/-- Take the minimum only after normalizing at the same lag.
The triangle inequality is needed only under the second row. -/
theorem native_distance_clip : nativeDistanceClipContract := by
  intro U _ ν η _ _ q C a f h hq ha hm hn hi hj ht hν hη A F
  have hs := Real.sqrt_pos.mpr hq
  have hA : 0 ≤ A := div_nonneg ha hs.le
  have hp (x) : F x ∈ Icc 0 A :=
    ⟨le_min (div_nonneg (hn x) hs.le) hA, min_le_right _ _⟩
  have hmeas : Measurable F := (hm.div_const _).min measurable_const
  have hsub : ∀ᵐ x ∂η, A - F x ≤ h x / Real.sqrt q := by
    filter_upwards [ht] with x hx
    rcases le_total (f x / Real.sqrt q) A with hu | hu
    · rw [show F x = _ from min_eq_left hu, show A = a / Real.sqrt q from rfl,
        ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith only [hx.2]) hs.le
    rw [show F x = _ from min_eq_right hu, sub_self]
    exact div_nonneg hx.1 hs.le
  have h₁ : Integrable F ν := Integrable.of_bound hmeas.aestronglyMeasurable A
    (ae_of_all _ fun x => (abs_of_nonneg (hp x).1).trans_le (hp x).2)
  have h₂ : Integrable (fun x => A - F x) η :=
    Integrable.of_bound (measurable_const.sub hmeas).aestronglyMeasurable A
      (ae_of_all _ fun x => (abs_of_nonneg (sub_nonneg.mpr (hp x).2)).trans_le
        (sub_le_self _ (hp x).1))
  refine ⟨hmeas, hp, hsub, h₁, h₂, ?_, ?_⟩
  · refine (integral_mono h₁ (hi.div_const (Real.sqrt q)) (fun x => min_le_left _ _)).trans ?_
    rw [integral_div]
    exact (div_le_iff₀ hs).mpr hν
  refine (integral_mono_ae h₂ (hj.div_const _) hsub).trans ?_
  rw [integral_div]
  exact (div_le_iff₀ hs).mpr hη

end DifferentialGeometry.PDE.RicciFlow
end
