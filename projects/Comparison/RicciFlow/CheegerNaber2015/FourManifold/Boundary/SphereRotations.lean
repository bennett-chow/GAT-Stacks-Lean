/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Metric.Sphere.Isometry.OrthogonalAction
import DifferentialGeometry.Analysis.Integration.Measure.Pullback
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Rotation invariance of intrinsic round area and polar angular measure -/

noncomputable section
open Manifold Set Metric MeasureTheory
open scoped Manifold ContDiff Pointwise ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Integral.Measure

section Borel
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [m : MeasurableSpace M] [hb : BorelSpace M]

/-- Riemannian volume in the caller's Borel measurable structure. In particular this applies
to the subtype measurable structure used for Euclidean angular measure on a sphere. -/
def borelMetricVolume (g : SmoothRiemannianMetric I M) : Measure M := by
  have h := hb.measurable_eq
  subst m
  exact riemannianVolumeMeasure I M g

theorem borelMetricVolume_apply (g : SmoothRiemannianMetric I M) (s : Set M) :
    borelMetricVolume g s = riemannianVolumeMeasure I M g s := by
  have h := hb.measurable_eq
  subst m
  rfl

instance borelMetricVolumeFinite [CompactSpace M] (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (borelMetricVolume g) := by
  have h := hb.measurable_eq
  subst m
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  exact (inferInstance : IsFiniteMeasure μ)

theorem borelMetricVolume_map_symm [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    (Φ : M ≃ₘ⟮I, I⟯ M) :
    Measure.map Φ.symm (borelMetricVolume g) = borelMetricVolume (Diffeomorph.pullbackMetric g Φ) :=
  by
    have h := hb.measurable_eq
    subst m
    exact (riemannianVolumeMeasure_pullback g Φ).symm

theorem borelMetricVolume_le (g h : SmoothRiemannianMetric I M) {Q : ℝ} (hQ : 0 < Q)
    (hh : ∀ x : M, ∀ v : TangentSpace I x, h.inner x v v ≤ Q * g.inner x v v) :
    borelMetricVolume h ≤ ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) •
      borelMetricVolume g := by
  have h := hb.measurable_eq
  subst m
  exact volumeMeasure_le g _ hQ hh

end Borel

section Sphere
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [m : MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

theorem measurePreserving_sphereMap_round (e : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereMap e) (borelMetricVolume (roundMetric (n := n) (E := E)))
      (borelMetricVolume (roundMetric (n := n) (E := E))) := by
  refine ⟨(sphereDiffeo (n := n) e).continuous.measurable,?_⟩
  have h := borelMetricVolume_map_symm (roundMetric (n := n) (E := E)) (sphereDiffeo e.symm)
  rw [pullbackMetric_round_eq] at h
  exact h

theorem measurePreserving_sphereMap_angular (e : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereMap e) (volume : Measure E).toSphere volume.toSphere := by
  have hmeas : Measurable (sphereMap e) :=
    ((e.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  refine ⟨hmeas,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hmeas hs,Measure.toSphere_apply' _ (hmeas hs),Measure.toSphere_apply' _ hs]
  congr 1
  let C (s : Set (sphere (0:E) 1)) := Ioo (0:ℝ) 1 • (Subtype.val '' s)
  have hpre : C (sphereMap e ⁻¹' s) = e ⁻¹' C s := by
    ext z
    constructor
    · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨r,hr,_,⟨sphereMap e u,hu,rfl⟩,(e.map_smul _ _).symm⟩
    · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,hz⟩
      have hu' : sphereMap e (sphereMap e.symm u) = u := Subtype.ext (e.apply_symm_apply _)
      refine ⟨r,hr,_,⟨sphereMap e.symm u,?_,rfl⟩,?_⟩
      · change sphereMap e (sphereMap e.symm u) ∈ s
        rwa [hu']
      · apply e.injective
        rwa [e.map_smul,sphereMap_coe,e.apply_symm_apply]
  change volume (C (sphereMap e ⁻¹' s)) = volume (C s)
  rw [hpre]
  exact e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding _

end Sphere
end DifferentialGeometry.FourManifold
