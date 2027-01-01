/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialCompactInputs
import ScalarMeasure

/-! # Restore the prescribed top-power measure after the compact solve -/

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

/-- The two normalizing factorials agree on this carrier.
No Kähler condition is needed to change the reference measure. -/
def SpatialChangeVolume (h g : Met) : Prop :=
  kahlerVolume g = (kahlerVolume h).withDensity
    (fun y => ENNReal.ofReal (riemannianVolumeDensity h g y))

/-- Convert relative volume in the positive class to the original
measure. The prescribed scalar is changed only inside the solve. -/
def SpatialPrescribedEquation (h : Met) (θ : Form₂) (l : ℝ) (z : Sc) : Prop :=
  IsClosedReal11 θ → (∀ y, PosAt θ y) → 0 < l →
  ∃ (g : Met) (u : Sc), CanonicalKahlerPotential.IsKahler g ∧
    canonicalFundamentalForm g = θ + manifoldDdc J u u.contMDiff ∧
    kahlerVolume g = (kahlerVolume h).withDensity
      (fun y => ENNReal.ofReal (Real.exp (l * u y + z y)))


end MMPCheck.Projective
end
