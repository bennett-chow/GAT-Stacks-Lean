/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedDiagonalTransfer
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Exact kernel-density identities on embedded comparison domains

These identities keep the approximating carrier distinct from the original
comparison domain. The local measure representation is the change-of-variables
input furnished by a smooth embedding and its relative volume density.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy

/-- The real density formula on a measurable comparison domain. -/
theorem kernel_setIntegral_withDensity
    {X : Type*} [MeasurableSpace X] (m : Measure X) (ρ : X → ℝ≥0)
    (hρ : Measurable ρ) (f : X → ℝ) {K : Set X} (hK : MeasurableSet K) :
    (∫ x in K, f x ∂m.withDensity (fun x => (ρ x : ℝ≥0∞))) =
      ∫ x in K, f x * (ρ x : ℝ) ∂m := by
  rw [restrict_withDensity hK, integral_withDensity_eq_integral_smul hρ]
  congr 1
  ext x
  simp only [NNReal.smul_def, smul_eq_mul, mul_comm]

/-- A compactly supported error on an approximating manifold has exactly its
pulled-back integral against the local density. The carrier and the density
are tied by an equality of actual measures. -/
theorem embedded_kernel_integral_eq_density_integral
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure X) (ν : Measure Y) (ρ : X → ℝ≥0) (hρ : Measurable ρ)
    (e : X → Y) (he : MeasurableEmbedding e)
    (hmeasure : ν.restrict (range e) = Measure.map e (m.withDensity (fun x => (ρ x : ℝ≥0∞))))
    (f : Y → ℝ) (hf : StronglyMeasurable f) (hout : ∀ y, y ∉ range e → f y = 0) :
    (∫ y, f y ∂ν) = ∫ x, f (e x) * (ρ x : ℝ) ∂m := by
  rw [cutoff_heat_integral_eq_compact_integral ν f (range e) hout]
  change (∫ y, f y ∂ν.restrict (range e)) = _
  rw [hmeasure, integral_map he.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul hρ]
  congr 1
  ext x
  simp only [NNReal.smul_def, smul_eq_mul, mul_comm]

end RicciFlow.VolumeDichotomy
