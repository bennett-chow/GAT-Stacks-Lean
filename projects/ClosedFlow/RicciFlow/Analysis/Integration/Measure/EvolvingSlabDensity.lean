/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.EvolvingSlabVolume
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityContinuity

/-!
# Density on a closed evolving Riemannian slab

Only the actual chart Gram coefficients on the closed band are controlled.
The measurable ambient function is the slab indicator; the raw density is
almost everywhere strongly measurable for the restricted reference product.

Source convention: Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`,
`Prop_weak_square` / `eq_weak_square_duality`, uses actual `dg_t dt`.
Chow–Lu–Ni, *Hamilton's Ricci Flow*, GSM77, `tex/chapters/chapter2.tex`,
`volume form local coord formula`, gives the local square-root determinant.
Its orientation convention imposes no orientation on this positive density.
These passages motivate the measure convention, rather than assert this lemma.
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

/-- Closed-band chart regularity gives continuity of the actual density,
measurability of its zero extension, and almost everywhere measurability of
the raw density for the actual restricted reference product. -/
theorem bandDensity (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hg : BandChartGram g a b) (q : SmoothRiemannianMetric I M) :
    ContinuousOn (volumeRatio q g) (slab (M := M) a b) ∧
    Continuous (fun z : ↥(Icc a b) × M =>
      riemannianVolumeDensity q (g (z.1 : ℝ)) z.2) ∧
    Measurable ((slab (M := M) a b).indicator (volumeRatio q g)) ∧
    AEStronglyMeasurable (volumeRatio q g) (referenceProduct q a b) ∧
    AEMeasurable (fun z => ENNReal.ofReal (volumeRatio q g z))
      (referenceProduct q a b) := by
  classical
  let : SecondCountableTopology M := by
    let := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  let : SigmaFinite (riemannianVolumeMeasure (I := I) (M := M) q) :=
    riemannianVolumeMeasure_sigmaFinite q
  have hc : ContinuousOn (volumeRatio q g) (slab (M := M) a b) :=
    riemannianVolumeDensity_family_continuousOn q g hg
  have hs : MeasurableSet (slab (M := M) a b) :=
    measurableSet_Icc.prod MeasurableSet.univ
  have hm : Measurable ((slab (M := M) a b).indicator (volumeRatio q g)) :=
    hc.measurable_piecewise continuousOn_const hs
  have hae : (slab (M := M) a b).indicator (volumeRatio q g) =ᵐ[referenceProduct q a b]
      volumeRatio q g := by
    have hmem : ∀ᵐ z ∂referenceProduct q a b, z ∈ slab (M := M) a b := by
      rw [referenceProduct, slabTime, Measure.restrict_prod_eq_prod_univ]
      exact ae_restrict_mem hs
    filter_upwards [hmem] with z hz
    exact indicator_of_mem hz _
  have hraw : AEStronglyMeasurable (volumeRatio q g) (referenceProduct q a b) :=
    hm.aestronglyMeasurable.congr hae
  refine ⟨hc, ?_, hm, hraw, hraw.aemeasurable.ennreal_ofReal⟩
  exact hc.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun z => ⟨z.1.property, mem_univ z.2⟩)

end RicciFlow.Analysis.Integration.Measure.EvolvingSlabVolume
