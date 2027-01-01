/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineSurfaceMass
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Curvature-scale mass quantization and bounded surface curvature

The local geometric inputs are scalar comparability and area noncollapse on an
actual measurable set inside the unit ball. The weighted measure is the genuine
scalar-curvature measure `volume.withDensity (ENNReal.ofReal ∘ S)`.
-/
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
namespace RicciFlow.VolumeDichotomy

/-- Scalar comparability and two-dimensional noncollapse give a positive amount
of actual scalar-curvature mass independent of the curvature scale Q. -/
theorem curvature_mass_lower_of_scalar_and_area
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : X → ℝ)
    {E : Set X} (hE : MeasurableSet E) {Q c κ : ℝ} (hQ : 0 < Q)
    (hc : 0 ≤ c) (_hκ : 0 ≤ κ)
    (hscalar : ∀ x ∈ E, c * Q ≤ S x)
    (harea : ENNReal.ofReal (κ / Q) ≤ μ E) :
    ENNReal.ofReal (c * κ) ≤ (μ.withDensity (fun x => ENNReal.ofReal (S x))) E := by
  rw [withDensity_apply _ hE]
  calc
    ENNReal.ofReal (c * κ) = ENNReal.ofReal (c * Q) * ENNReal.ofReal (κ / Q) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hc hQ.le)]
      congr 1
      field_simp
    _ ≤ ENNReal.ofReal (c * Q) * μ E := mul_le_mul_right harea _
    _ = ∫⁻ _ in E, ENNReal.ofReal (c * Q) ∂μ := by simp
    _ ≤ ∫⁻ x in E, ENNReal.ofReal (S x) ∂μ :=
      setLIntegral_mono' hE (fun x hx => ENNReal.ofReal_le_ofReal (hscalar x hx))

/-- A complete proper surface has bounded scalar once finite total scalar mass,
scalar comparability, and curvature-scale area noncollapse have been supplied.
The sets may be the actual curvature-scale balls. -/
theorem surface_scalar_bounded_of_curvature_scale_area
    {X : Type*} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (S : X → ℝ)
    (hS : Continuous S) [IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (S x)))]
    (p : X) (A c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hlocal : ∀ x, A ≤ S x → ∃ (E : Set X) (Q : ℝ),
      MeasurableSet E ∧ E ⊆ ball x 1 ∧ 0 < Q ∧
      (∀ y ∈ E, c * Q ≤ S y) ∧ ENNReal.ofReal (κ / Q) ≤ μ E) :
    ∃ B : ℝ, ∀ x, S x ≤ B := by
  apply surface_scalar_bounded_of_finite_curvature_mass
    (μ.withDensity (fun x => ENNReal.ofReal (S x))) S hS p A
    (ENNReal.ofReal (c * κ)) (ENNReal.ofReal_pos.mpr (mul_pos hc hκ))
  intro x hx
  obtain ⟨E, Q, hE, hsub, hQ, hcomp, hvol⟩ := hlocal x hx
  exact (curvature_mass_lower_of_scalar_and_area μ S hE hQ hc.le hκ.le hcomp hvol).trans
    (measure_mono hsub)

end RicciFlow.VolumeDichotomy
