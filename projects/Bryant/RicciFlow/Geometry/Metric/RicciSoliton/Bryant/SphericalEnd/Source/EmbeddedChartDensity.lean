/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Transport of an arbitrary density through an embedded measurable chart -/
open Set MeasureTheory
open scoped ENNReal
namespace BryantBlueprint.SphericalEnd

/-- Restricting a weighted measure to a Borel embedded chart pulls back both
its volume and its density. The measure identity needs no global regularity
of the density outside the open chart. -/
theorem comap_weighted_chart {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {χ : X → Y} (hχ : MeasurableEmbedding χ) (m : Measure Y) (u : Y → ℝ≥0∞) :
    (m.withDensity u).comap χ = (m.comap χ).withDensity (u ∘ χ) := by
  ext A hA
  rw [hχ.comap_apply,withDensity_apply _ (hχ.measurableSet_image.mpr hA),
    withDensity_apply _ hA,hχ.restrict_comap]
  change (∫⁻ y in χ '' A, u y ∂m) = ∫⁻ x, u (χ x) ∂((m.restrict (χ '' A)).comap χ)
  rw [← hχ.lintegral_map u,hχ.map_comap,Measure.restrict_restrict hχ.measurableSet_range,
    inter_eq_right.mpr (image_subset_range _ _)]

end BryantBlueprint.SphericalEnd
