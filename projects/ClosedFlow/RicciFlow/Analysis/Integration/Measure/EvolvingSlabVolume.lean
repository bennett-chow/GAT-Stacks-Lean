/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Evolving Riemannian slab volume

The canonical measure uses the metric at the initial time as reference and the raw
positive Riemannian density. Support and time-slice nullity need no joint
regularity or measurability of the actual metric family.

Source convention: Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`,
`Prop_weak_square` / `eq_weak_square_duality`, uses actual `dg_t dt`.
Chow–Lu–Ni, *Hamilton's Ricci Flow*, GSM77, `tex/chapters/chapter2.tex`,
`volume form local coord formula`, motivates the density convention. That book's
oriented volume form is used only as a source cross-reference: the measure here
is positive and unoriented. The support proof is measure theoretic.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Analysis.Integration.Measure.EvolvingSlabVolume

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The closed time slab with unrestricted spatial carrier. -/
def slab (a b : ℝ) : Set (ℝ × M) := Icc a b ×ˢ univ

/-- Only actual chart coefficients on the CLOSED band are controlled.
No condition on g outside Icc a b, and no Ricci/heat equation. -/
def BandChartGram (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) : Prop :=
  ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
    ContinuousOn (fun z : ℝ × M => chartGramMatrix (I := I) (g z.1) α z.2 i j)
      (Icc a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet)

/-- Lebesgue time measure restricted to the closed band. -/
def slabTime (a b : ℝ) : Measure ℝ := volume.restrict (Icc a b)

/-- The restricted time measure times the actual reference Riemannian volume. -/
def referenceProduct (q : SmoothRiemannianMetric I M) (a b : ℝ) :
    Measure (ℝ × M) :=
  (slabTime a b).prod (riemannianVolumeMeasure (I := I) (M := M) q)

/-- The actual positive Riemannian volume density relative to `q`. -/
def volumeRatio (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (z : ℝ × M) : ℝ :=
  riemannianVolumeDensity q (g z.1) z.2

/-- Pointwise definition is available before any joint measurability theorem. -/
def slabVolumeWithReference (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) : Measure (ℝ × M) :=
  (referenceProduct q a b).withDensity (fun z => ENNReal.ofReal (volumeRatio q g z))

/-- Canonical slab volume with the actual initial metric `g a` as reference. -/
def slabVolume (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) :
    Measure (ℝ × M) :=
  ((volume.restrict (Icc a b)).prod
    (riemannianVolumeMeasure (I := I) (M := M) (g a))).withDensity
      (fun z => ENNReal.ofReal (riemannianVolumeDensity (g a) (g z.1) z.2))

/-- The canonical slab volume is supported on its closed slab, every time
slice is null, and zero-length or reversed bands have zero volume. These facts
hold for every actual metric family, with no condition outside the band. -/
theorem slabVolume_support_and_degeneracy
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) :
    (slabVolume g a b) (slab (M := M) a b)ᶜ = 0 ∧
    (∀ t : ℝ, (slabVolume g a b) ({t} ×ˢ (univ : Set M)) = 0) ∧
    slabVolume g a a = 0 ∧
    (b < a → slabVolume g a b = 0) := by
  let : SigmaFinite (riemannianVolumeMeasure (I := I) (M := M) (g a)) :=
    riemannianVolumeMeasure_sigmaFinite (g a)
  have hnull (s : Set ℝ) (hs : (volume.restrict (Icc a b)) s = 0) :
      ((volume.restrict (Icc a b)).prod
        (riemannianVolumeMeasure (I := I) (M := M) (g a))) (s ×ˢ (univ : Set M)) = 0 := by
    rw [Measure.prod_prod, hs, zero_mul]
  have hac := withDensity_absolutelyContinuous
    ((volume.restrict (Icc a b)).prod
      (riemannianVolumeMeasure (I := I) (M := M) (g a)))
    (fun z => ENNReal.ofReal (riemannianVolumeDensity (g a) (g z.1) z.2))
  refine ⟨hac ?_, fun t => hac ?_, ?_, ?_⟩
  · have hcompl : (slab (M := M) a b)ᶜ = (Icc a b)ᶜ ×ˢ (univ : Set M) := by
      ext z
      simp [slab]
    rw [hcompl]
    exact hnull _ (by simp)
  · apply hnull
    rw [Measure.restrict_apply (measurableSet_singleton t)]
    exact measure_mono_null inter_subset_left (measure_singleton t)
  · simp [slabVolume]
  · intro hba
    simp [slabVolume, Icc_eq_empty_of_lt hba]

end RicciFlow.Analysis.Integration.Measure.EvolvingSlabVolume
