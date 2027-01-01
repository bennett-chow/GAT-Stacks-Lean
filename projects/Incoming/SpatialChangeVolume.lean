/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialVolumeInputs

/-! # Change of metric in the top-power measure -/

noncomputable section

open Filter Set DifferentialGeometry ComplexManifold
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)


open ComplexManifold.PotentialCurrent
open private chart_twist from OriginalKahlerConnectionSources

local notation "Form₂" => DifferentialForm I G 2
local notation "J" => canonicalRealTangentJ (E := E) (M := G)
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open Metric

open scoped Matrix.Norms.Elementwise
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

local notation "Met" => SmoothRiemannianMetric I G

open MeasureTheory DifferentialGeometry.Integral.Measure
variable [T2Space G] [CompactSpace G]
private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩

/-- The same factorial multiplies each Riemannian volume.
It commutes with the physical density on the original carrier. -/
theorem spatial_change_volume (h g : Met) : SpatialChangeVolume h g := by
  unfold SpatialChangeVolume kahlerVolume
  let μ := riemannianVolumeMeasure I G h
  let d := riemannianVolumeDensity h g
  let c : ℝ := (Module.finrank ℂ E).factorial
  have md : Measurable (fun y => ENNReal.ofReal (d y)) :=
    ENNReal.measurable_ofReal.comp (riemannianVolumeDensity_contMDiff h g).continuous.measurable
  have mc : Measurable (fun _ : G => ENNReal.ofReal c) := measurable_const
  rw [riemannianVolumeMeasure_eq_withDensity h g,← withDensity_mul μ md mc,
    ← withDensity_mul μ mc md, mul_comm]


end MMPCheck.Projective
end
