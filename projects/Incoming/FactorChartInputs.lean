/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ResolvedStepInputs
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscFactorChart

/-! # Construct component charts from local factorizations and rank drop -/

noncomputable section

open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.MixedTrace
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "I" => 𝓘(ℝ, E)
local notation "vol" => riemannianVolumeMeasure I G

open ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm (add_wedge wedge_comm differentialWedge pullback)
open DifferentialGeometry.PDE.RicciFlow
open Manifold
open FCapacityReferenceVolumeRicciProof
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog

/-- Use simultaneous normal crossings data on the compact resolution.
The rank condition is tested only on the incident axes. The full-volume
open, its restricted tensors and the individual patches are conclusions. -/
def FactorCharts {ι : Type*} (d : ℕ) (h : SmoothRiemannianMetric I G)
    (A : Form E G 2) (t : ι → Sc) : Prop :=
  Module.finrank ℂ E = d + 2 → CanonicalKahlerPotential.IsKahler h →
  IsSemipositive11 A →
  (∀ p, nativeDiscFactorData (fun x i => t i x) A d p) →
  ∀ i, ComponentCharts h A d (t i)

end MMPCheck.Projective
end
