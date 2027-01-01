/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.EvolvingSlabReference
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Bochner density transport on an evolving Riemannian slab

The actual positive finite density gives mutual absolute continuity with every
smooth reference product, and transports real Bochner integrability and integrals.
Only closed-band chart regularity is used; off-band values are unrestricted.

Source convention: Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`,
`Prop_weak_square` / `eq_weak_square_duality`, uses actual `dg_t dt`.
Chow–Lu–Ni, *Hamilton's Ricci Flow*, GSM77, `tex/chapters/chapter2.tex`,
`volume form local coord formula`, motivates the positive density convention.
Its oriented volume form supplies no orientation hypothesis here. These passages
are source cross-references; the proof uses the accepted measure identity and
almost everywhere measurable finite-density Bochner transport.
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

/-- Every smooth reference product detects the same almost everywhere strong
measurability as the canonical slab measure. The actual density transports genuine
real Bochner integrability and the integral of every integrable real function. -/
theorem slabVolume_bochner_density
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hg : BandChartGram g a b) (q : SmoothRiemannianMetric I M) (F : ℝ × M → ℝ) :
    (AEStronglyMeasurable F (slabVolume g a b) ↔
      AEStronglyMeasurable F (referenceProduct q a b)) ∧
    (Integrable F (slabVolume g a b) ↔
      Integrable (fun z => volumeRatio q g z * F z) (referenceProduct q a b)) ∧
    (Integrable F (slabVolume g a b) →
      (∫ z, F z ∂slabVolume g a b) =
        ∫ z, volumeRatio q g z * F z ∂referenceProduct q a b) := by
  have hmeas := (bandDensity g a b hg q).2.2.2.2
  have hpos (z : ℝ × M) : 0 < volumeRatio q g z :=
    riemannianVolumeDensity_pos q (g z.1) z.2
  have hne : ∀ᵐ z ∂referenceProduct q a b,
      ENNReal.ofReal (volumeRatio q g z) ≠ 0 :=
    Filter.Eventually.of_forall (fun z => ne_of_gt (ENNReal.ofReal_pos.mpr (hpos z)))
  have hfinite : ∀ᵐ z ∂referenceProduct q a b,
      ENNReal.ofReal (volumeRatio q g z) < (∞ : ℝ≥0∞) :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hreal (z : ℝ × M) : (ENNReal.ofReal (volumeRatio q g z)).toReal =
      volumeRatio q g z := ENNReal.toReal_ofReal (le_of_lt (hpos z))
  rw [← (slabVolume_reference_independence g a b hg q (g a)).2]
  unfold slabVolumeWithReference
  refine ⟨⟨?_, ?_⟩, ?_, fun _ => ?_⟩
  · exact AEStronglyMeasurable.mono_ac (withDensity_absolutelyContinuous' hmeas hne)
  · exact AEStronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
  · simpa only [hreal, smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul₀' hmeas hfinite (g := F))
  · simpa only [hreal, smul_eq_mul] using
      (integral_withDensity_eq_integral_toReal_smul₀ hmeas hfinite F)

end RicciFlow.Analysis.Integration.Measure.EvolvingSlabVolume
