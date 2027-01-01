/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted restriction of the trace to a common resolution open.
-/
import AtlasVolumes
import TransferTrace
import ResolutionPositive

/-! # The two smooth volumes on a common regular open

A change of resolution on the common open is a diffeomorphism onto
an open subset of the resolution in the trace hypothesis.
-/

noncomputable section
open Set Filter MeasureTheory Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.ComplexDifferential ComplexManifold.PotentialCurrent
open scoped Manifold ContDiff Topology

namespace MMPCheck
attribute [local instance] ComplexManifold.realIsManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {S M : Type} [TopologicalSpace S] [TopologicalSpace M]
    [ChartedSpace E S] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ S] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space S] [T2Space M] [SigmaCompactSpace S] [SigmaCompactSpace M]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
private local instance : MeasurableSpace S := borel S
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace S := ⟨rfl⟩
private local instance : BorelSpace M := ⟨rfl⟩

/-- Comparing two arbitrary smooth background metrics preserves null sets
under inverse image on the common regular open. -/
theorem resolution_volume_change (g : SmoothRiemannianMetric II S)
    (h : SmoothRiemannianMetric II M) (D : TopologicalSpace.Opens M)
    (e : S ≃ₘ⟮IC, IC⟯ D) :
    Measure.QuasiMeasurePreserving (fun x => (e x).val)
      (riemannianVolumeMeasure II S g) (riemannianVolumeMeasure II M h) := by
  let : MeasurableSpace D := borel D
  let : BorelSpace D := ⟨rfl⟩
  let : SigmaCompactSpace D := isSigmaCompact_iff_sigmaCompactSpace.mp
    (isSigmaCompact_of_isOpen II D.isOpen)
  let b : S ≃ₘ⟮II, II⟯ D :=
    ⟨e.toEquiv, SchwarzPotential.contMDiff_real_of_complex e.contMDiff,
      SchwarzPotential.contMDiff_real_of_complex e.symm.contMDiff⟩
  let G := Diffeomorph.pullbackMetricCross (h.restrictOpen D) b
  have hac : riemannianVolumeMeasure II S g ≪ riemannianVolumeMeasure II S G := by
    rw [riemannianVolumeMeasure_eq_withDensity G g]
    exact withDensity_absolutelyContinuous _ _
  have hm : Measure.QuasiMeasurePreserving b (riemannianVolumeMeasure II S g)
      (riemannianVolumeMeasure II D (h.restrictOpen D)) := by
    refine ⟨b.continuous.measurable, ?_⟩
    rw [← (atlas_volume b (h.restrictOpen D)).map_eq]
    exact hac.map b.continuous.measurable
  have hi : Measure.QuasiMeasurePreserving (Subtype.val : D → M)
      (riemannianVolumeMeasure II D (h.restrictOpen D)) (riemannianVolumeMeasure II M h) := by
    refine ⟨continuous_subtype_val.measurable, ?_⟩
    rw [map_riemannianVolumeMeasure_restrictOpen h D]
    exact Measure.restrict_le_self.absolutelyContinuous
  exact hi.comp hm

/-- The resolution in the trace hypothesis can be changed before
testing uniform convergence. The normalizations agree on the specified
isomorphism open at every proper time and at the initial potential. -/
theorem prescribed_resolution_trace (g : SmoothRiemannianMetric II S)
    (h : SmoothRiemannianMetric II M) (D : TopologicalSpace.Opens M)
    (e : S ≃ₘ⟮IC, IC⟯ D) [IsFiniteMeasure (riemannianVolumeMeasure II S g)]
    {G : ℝ → M → ℝ} {g₀ : M → ℝ} {F : ℝ → S → ℝ} {U : S → ℝ}
    {T : ℝ} (hT : 0 < T) (continuous : ∀ t ∈ Ioo 0 T, Continuous (F t))
    (matchT : ∀ t ∈ Ioo 0 T, ∀ x, F t x = G t (e x))
    (matchU : ∀ x, U x = g₀ (e x))
    (tr : Tendsto (fun t => eLpNorm (G t - g₀) 1 (riemannianVolumeMeasure II M h))
      (𝓝[>] 0) (𝓝 0)) :
    TendstoInMeasure (riemannianVolumeMeasure II S g) F (𝓝[>] 0) U := by
  apply transfer_trace (resolution_volume_change g h D e) _ (funext matchU) tr
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  exact ⟨(continuous t ht).aestronglyMeasurable, funext (matchT t ht)⟩

end MMPCheck
end
