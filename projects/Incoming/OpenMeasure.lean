/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted descent in the given scalar normalization.
-/
import FiniteWeight
import WitnessVolume

noncomputable section
open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck
open Projective DifferentialGeometry.PDE.RicciFlow
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

private local instance (D : TopologicalSpace.Opens N) : MeasurableSpace D := borel D
private local instance (D : TopologicalSpace.Opens N) : BorelSpace D := ⟨rfl⟩

open private comap_density from VolumePullback

/-- The same measure identity survives restriction to a smaller open.
Here the target measure is completely arbitrary. -/
theorem open_measure (D : TopologicalSpace.Opens N) [SigmaCompactSpace D]
    (h : SmoothRiemannianMetric II N) (W : N → ℝ) {V : Type*} [MeasurableSpace V]
    {i : N → V} (hi : MeasurableEmbedding i) (μ : Measure V)
    (he : adaptedVolume h W = μ.comap i) :
    adaptedVolume (h.restrictOpen D) (fun x : D => W x) =
      μ.comap (fun x : D => i x) := by
  have hj : Topology.IsOpenEmbedding (Subtype.val : D → N) :=
    D.isOpen.isOpenEmbedding_subtypeVal
  have mj : MeasurableEmbedding (Subtype.val : D → N) := hj.measurableEmbedding
  have eq : riemannianVolumeMeasure II D (h.restrictOpen D) =
      (riemannianVolumeMeasure II N h).comap (Subtype.val : D → N) := by
    rw [← mj.comap_map (riemannianVolumeMeasure II D (h.restrictOpen D)),
      map_riemannianVolumeMeasure_restrictOpen h D]
    ext s hs
    rw [mj.comap_apply, mj.comap_apply, Measure.restrict_apply (mj.measurableSet_image.mpr hs),
      inter_eq_left.mpr (fun _ hy => by obtain ⟨x, -, rfl⟩ := hy; exact x.property)]
  change _ = μ.comap (i ∘ (Subtype.val : D → N))
  rw [← Measure.comap_comap (fun _ hs => mj.measurableSet_image.mpr hs) hi.injective
    (fun _ hs => hi.measurableSet_image.mpr hs), ← he]
  unfold adaptedVolume
  rw [comap_density mj, eq]
  rfl


end MMPCheck
end
