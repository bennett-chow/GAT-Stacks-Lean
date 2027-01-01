/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.Measure.RealAffinePreimage
import RicciFlow.MeasureTheory.Measure.ProbabilityMap

/-!
# Deprecated names of `PairRescaling` and `PairRescalingDistance`

The foundations line (integration step IC-1) renamed or removed public declarations of main's
`Bamler/MetricFlow/PairRescaling.lean` and `PairRescalingDistance.lean` (integration advisory A6,
the project notes §4). This file
keeps the old names available, deprecated since 2026-10-31, for out-of-tree consumers of main.
`PairRescaling` imports it, so every module that provided the old names still provides them.

- `Bamler.MetricFlow.volume_preimage_affine`: alias of `Real.volume_preimage_affine`.
- `Bamler.MetricFlow.nullMeasurableSet_preimage_affine`: alias of
  `Real.nullMeasurableSet_preimage_affine`.
- `MeasureTheory.ProbabilityMeasure.map_map_map`: removed on IC-1 in favour of a private helper
  of `PairRescalingDistance`. It is the composite of two `ProbabilityMeasure.map_map`
  (`RicciFlow.MeasureTheory.Measure.ProbabilityMap`), so it is re-added here verbatim (statement
  and proof of main), deprecated, with no public replacement.

`MeasureTheory.ProbabilityMeasure.wassersteinOnePrimal_map_dilation` kept its name and type; it
moved to `RicciFlow.MeasureTheory.WassersteinOne.PrimalDilation`, which `PairRescalingDistance`
imports, so it needs no alias.
-/

namespace Bamler.MetricFlow

@[deprecated (since := "2026-10-31")]
alias volume_preimage_affine := Real.volume_preimage_affine

@[deprecated (since := "2026-10-31")]
alias nullMeasurableSet_preimage_affine := Real.nullMeasurableSet_preimage_affine

end Bamler.MetricFlow

namespace MeasureTheory.ProbabilityMeasure

/-- Three successive measurable pushforwards compose. -/
@[deprecated "use `MeasureTheory.ProbabilityMeasure.map_map` twice" (since := "2026-10-31")]
theorem map_map_map {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W] (μ : ProbabilityMeasure X) {f : X → Y} {g : Y → Z}
    {h : Z → W} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    ((μ.map f).map g).map h = μ.map (h ∘ g ∘ f) := by
  rw [map_map _ hg hf, map_map _ hh (hg.comp hf)]

end MeasureTheory.ProbabilityMeasure
