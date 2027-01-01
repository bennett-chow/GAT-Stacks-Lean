/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted transport of the positive-time scalar volume identity.
-/
import ScalarMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # The scalar volume equation on the common open

The pullback of the prescribed measure is its comap under the embedding.
Computing on each measurable image suffices even if the embedding misses
a set of positive measure for the unweighted reference measure.
-/

noncomputable section
open Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

namespace MMPCheck

private theorem comap_density {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {k : A → B} (hk : MeasurableEmbedding k) (μ : Measure B) (w : B → ℝ≥0∞) :
    (μ.withDensity w).comap k = (μ.comap k).withDensity (w ∘ k) := by
  ext s hs
  rw [hk.comap_apply, withDensity_apply _ (hk.measurableSet_image.mpr hs),
    withDensity_apply _ hs]
  have hm : ((μ.comap k).restrict s).map k = μ.restrict (k '' s) := by
    rw [hk.restrict_comap, hk.map_comap, Measure.restrict_restrict hk.measurableSet_range,
      inter_eq_right.mpr (image_subset_range k s)]
  rw [← hm]
  exact hk.lintegral_map (μ := (μ.comap k).restrict s) w

attribute [local instance] ComplexManifold.realIsManifold

variable {E S V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace S] [TopologicalSpace V] [ChartedSpace E S] [ChartedSpace E V]
    [IsManifold 𝓘(ℂ, E) ∞ S] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space S] [T2Space V] [SigmaCompactSpace S] [SigmaCompactSpace V]

private local instance : MeasurableSpace S := borel S
private local instance : BorelSpace S := ⟨rfl⟩
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

/-- The same factorial normalizes both volumes, so the scalar density
pulls back by composition with the labelling map. -/
theorem volume_pullback (g : SmoothRiemannianMetric II S) (h : SmoothRiemannianMetric II V)
    (k : S → V) (hk : MeasurableEmbedding k)
    (hv : MeasurePreserving k (riemannianVolumeMeasure II S g) (riemannianVolumeMeasure II V h))
    (μ : Measure V) (w : V → ℝ≥0∞) (he : kahlerVolume h = μ.withDensity w) :
    kahlerVolume g = (μ.comap k).withDensity (w ∘ k) := by
  rw [← comap_density hk μ w, ← he]
  unfold kahlerVolume
  rw [comap_density hk, ← hv.map_eq, hk.comap_map]
  rfl

end MMPCheck
end
