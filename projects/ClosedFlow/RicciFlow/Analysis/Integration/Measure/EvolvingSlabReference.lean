/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.EvolvingSlabDensity

/-!
# Reference independence of evolving Riemannian slab volume

The fixed spatial change of reference is lifted to the restricted product.
Raw density measurability is transported between these equivalent products;
no measurability or regularity of the actual family off the band is used.

Source convention: Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`,
`Prop_weak_square` / `eq_weak_square_duality`, uses actual `dg_t dt`.
Chow–Lu–Ni, *Hamilton's Ricci Flow*, GSM77, `tex/chapters/chapter2.tex`,
`volume form local coord formula`, supplies the local square-root determinant
convention. Here it is a positive unoriented density. These source passages
motivate the convention; the proof uses the actual density cocycle and measures.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Analysis.Integration.Measure.EvolvingSlabVolume

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem referenceProduct_change
    (q r : SmoothRiemannianMetric I M) (a b : ℝ) :
    referenceProduct r a b = (referenceProduct q a b).withDensity
      (fun z => ENNReal.ofReal (riemannianVolumeDensity q r z.2)) := by
  let : SigmaFinite (riemannianVolumeMeasure (I := I) (M := M) q) :=
    riemannianVolumeMeasure_sigmaFinite q
  unfold referenceProduct
  rw [riemannianVolumeMeasure_eq_withDensity q r]
  exact prod_withDensity_right
    (ENNReal.measurable_ofReal.comp (riemannianVolumeDensity_contMDiff q r).continuous.measurable)

private theorem referenceProduct_ac
    (q r : SmoothRiemannianMetric I M) (a b : ℝ) :
    referenceProduct q a b ≪ referenceProduct r a b := by
  rw [referenceProduct_change r q a b]
  exact withDensity_absolutelyContinuous _ _

private theorem slabVolumeWithReference_eq
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hg : BandChartGram g a b) (q r : SmoothRiemannianMetric I M) :
    slabVolumeWithReference q g a b = slabVolumeWithReference r g a b := by
  have hf : Measurable (fun z : ℝ × M =>
      ENNReal.ofReal (riemannianVolumeDensity q r z.2)) :=
    (ENNReal.measurable_ofReal.comp
      (riemannianVolumeDensity_contMDiff q r).continuous.measurable).comp measurable_snd
  have hraw := (bandDensity g a b hg r).2.2.2.2.mono_ac (referenceProduct_ac q r a b)
  unfold slabVolumeWithReference
  rw [referenceProduct_change q r a b, ← withDensity_mul₀ hf.aemeasurable hraw]
  congr 1
  funext z
  change ENNReal.ofReal (riemannianVolumeDensity q (g z.1) z.2) =
    ENNReal.ofReal (riemannianVolumeDensity q r z.2) *
      ENNReal.ofReal (riemannianVolumeDensity r (g z.1) z.2)
  rw [← ENNReal.ofReal_mul (le_of_lt (riemannianVolumeDensity_pos q r z.2)),
    riemannianVolumeDensity_mul]

/-- The actual slab measure is independent of both arbitrary smooth reference
metrics and equals the canonical measure using the actual initial metric.
Only chart Gram regularity on the closed band is required. -/
theorem slabVolume_reference_independence
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hg : BandChartGram g a b) (q r : SmoothRiemannianMetric I M) :
    slabVolumeWithReference q g a b = slabVolumeWithReference r g a b ∧
    slabVolumeWithReference q g a b = slabVolume g a b := by
  exact ⟨slabVolumeWithReference_eq g a b hg q r,
    slabVolumeWithReference_eq g a b hg q (g a)⟩

end RicciFlow.Analysis.Integration.Measure.EvolvingSlabVolume
