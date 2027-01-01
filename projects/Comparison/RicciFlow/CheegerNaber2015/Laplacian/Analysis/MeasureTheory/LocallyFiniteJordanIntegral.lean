/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.MeasureTheory.SigmaFiniteJordan
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! Compact-test integration for native locally finite Jordan differences. -/
noncomputable section
open Set MeasureTheory
namespace MeasureTheory.Measure
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Native positive and negative measure differences represent the original
signed difference against every continuous compact test, even when the measures
have infinite total mass. -/
theorem integral_sub_eq_integral_measure_sub_sub_of_compact
    (μ ν : Measure X) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    {f : X → ℝ} (hf : Continuous f) (hK : HasCompactSupport f) :
    (∫ x, f x ∂μ) - (∫ x, f x ∂ν) =
      (∫ x, f x ∂(μ - ν)) - ∫ x, f x ∂(ν - μ) := by
  let K := tsupport f
  have hKm : MeasurableSet K := (isClosed_tsupport f).measurableSet
  let : IsFiniteMeasure (μ.restrict K) := ⟨by
    rw [restrict_apply_univ]
    exact hK.measure_lt_top⟩
  let : IsFiniteMeasure (ν.restrict K) := ⟨by
    rw [restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hi (ρ : Measure X) [IsFiniteMeasure ρ] : ρ.toSignedMeasure.Integrable f := by
    simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using
      hf.integrable_of_hasCompactSupport hK (μ := ρ)
  have he := congrArg (fun σ : SignedMeasure X => ∫ᵛ x, f x ∂<•σ)
    (sub_toSignedMeasure_eq_toSignedMeasure_sub (μ := μ.restrict K) (ν := ν.restrict K))
  rw [VectorMeasure.integral_sub_vectorMeasure (hi _) (hi _),
    VectorMeasure.integral_sub_vectorMeasure (hi _) (hi _),
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure] at he
  have hr (ρ : Measure X) : (∫ x in K, f x ∂ρ) = ∫ x, f x ∂ρ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _ hx => image_eq_zero_of_notMem_tsupport hx)
  rw [← restrict_sub_eq_restrict_sub_restrict hKm,
    ← restrict_sub_eq_restrict_sub_restrict hKm, hr, hr, hr, hr] at he
  exact he
end MeasureTheory.Measure
