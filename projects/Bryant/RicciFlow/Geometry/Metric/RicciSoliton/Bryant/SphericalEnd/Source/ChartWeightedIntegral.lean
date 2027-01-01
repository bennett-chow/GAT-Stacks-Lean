/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Removing a positive chart density from a local error integral -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace BryantBlueprint.SphericalEnd

/-- A density lower bound on the measured chart region transfers the global
weighted error to its unweighted restriction. This includes infinite integrals. -/
theorem mul_setLIntegral_le_of_comap_density {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {φ : X → Y} (hφ : MeasurableEmbedding φ) (μ : Measure Y) (vol : Measure X)
    (d : X → ℝ≥0∞) (hd : Measurable d) (hrow : μ.comap φ = vol.withDensity d)
    {U : Set X} (hU : MeasurableSet U) {c : ℝ≥0∞} (hc : ∀ x ∈ U, c ≤ d x)
    (e : Y → ℝ≥0∞) (he : Measurable e) :
    c * ∫⁻ x in U, e (φ x) ∂vol ≤ ∫⁻ y, e y ∂μ := by
  have hef := he.comp hφ.measurable
  calc
    _ = ∫⁻ x in U, c * e (φ x) ∂vol := (lintegral_const_mul c hef).symm
    _ ≤ ∫⁻ x in U, d x * e (φ x) ∂vol := lintegral_mono_ae <|
      (ae_restrict_mem hU).mono fun x hx => mul_le_mul_left (hc x hx) _
    _ ≤ ∫⁻ x, d x * e (φ x) ∂vol := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ x, e (φ x) ∂μ.comap φ := by
      rw [hrow]
      exact (lintegral_withDensity_eq_lintegral_mul vol hd hef).symm
    _ = ∫⁻ y in range φ, e y ∂μ := by rw [← hφ.lintegral_map, hφ.map_comap]
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

end BryantBlueprint.SphericalEnd
