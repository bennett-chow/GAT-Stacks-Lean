/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype
import DifferentialGeometry.Analysis.Integration.Measure.Pullback
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity

/-! # The two smooth volume measures in the initial trace argument

Use any smooth auxiliary metric on the compact resolution for Stokes.
On the full-measure open, absolute continuity suffices to return to
the prescribed physical metric. The density need not be bounded there.
-/

open Manifold Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold

namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℝ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V]

local notation "II" => 𝓘(ℝ, E)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens V) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens V) : BorelSpace U := ⟨rfl⟩

/-- The auxiliary metric restricted to the isomorphism open has finite
volume, without any assumption on the measure of the deleted set. -/
theorem scalar_volume_finite [CompactSpace V] (h : SmoothRiemannianMetric II V)
    (U : TopologicalSpace.Opens V) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen II U.isOpen)
    IsFiniteMeasure (riemannianVolumeMeasure II U (h.restrictOpen U)) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II U.isOpen)
  let : IsFiniteMeasure (riemannianVolumeMeasure II V h) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  have he : MeasurableEmbedding (Subtype.val : U → V) := U.isOpenEmbedding'.measurableEmbedding
  have hf := measure_lt_top ((riemannianVolumeMeasure II V h).restrict U) univ
  rw [← map_riemannianVolumeMeasure_restrictOpen h U, he.map_apply, preimage_univ] at hf
  exact ⟨hf⟩

/-- M here is the open of the resolution. The image U is an open set
of the physical regular locus V. The only deletion hypothesis is that
its complement is null for the given physical volume. -/
theorem scalar_volume_transfer (g : SmoothRiemannianMetric II M)
    (h : SmoothRiemannianMetric II V) (U : TopologicalSpace.Opens V)
    (p : M ≃ₘ⟮II, II⟯ U) (hfull : ∀ᵐ x ∂riemannianVolumeMeasure II V h, x ∈ U) :
    let j := fun y => (p y : V)
    MeasurableEmbedding j ∧
      riemannianVolumeMeasure II V h ≪ (riemannianVolumeMeasure II M g).map j := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II U.isOpen)
  have he : MeasurableEmbedding (Subtype.val : U → V) := U.isOpenEmbedding'.measurableEmbedding
  have hp : MeasurableEmbedding (p : M → U) := p.toHomeomorph.measurableEmbedding
  have hac : riemannianVolumeMeasure II U (h.restrictOpen U) ≪
      (riemannianVolumeMeasure II M g).map (p : M → U) := by
    rw [riemannianVolumeMeasure_eq_withDensity (Diffeomorph.pullbackMetric g p.symm)
      (h.restrictOpen U), riemannianVolumeMeasure_pullback g p.symm]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨he.comp hp, ?_⟩
  have hm := map_riemannianVolumeMeasure_restrictOpen h U
  rw [Measure.restrict_eq_self_of_ae_mem hfull] at hm
  rw [← hm]
  intro S hS
  rw [he.map_apply]
  apply hac
  rw [hp.map_apply]
  exact ((he.comp hp).map_apply _ _).symm.trans hS

end MMPCheck
