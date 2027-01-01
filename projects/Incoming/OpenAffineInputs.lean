/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SectionLawInputs
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenEndpoints
import RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianTest

/-! # Recovering the compact affine equation from the adapted open volume -/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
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
local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
local notation "vol" => riemannianVolumeMeasure II G

open ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm (add_wedge wedge_comm differentialWedge pullback)
open DifferentialGeometry.PDE.RicciFlow
open Manifold
open FCapacityReferenceVolumeRicciProof
local notation "Sc" => C^∞⟮II, G; ℝ⟯

open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow
open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicci
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry
variable {ι : Type*} [Fintype ι]

/-- The unsmoothed volume lives only on the regular open. It is
measured relative to the restriction of the same reference metric.
The smooth factor has logarithm q in these units. -/
def OpenStepVolume (Ω : TopologicalSpace.Opens G) (W : Ω → ℝ)
    (h : SmoothRiemannianMetric II G) (A A₀ : Form E G 2)
    (t : ι → Sc) (a : ι → ℝ) (q : Sc) (l : ℝ) : Prop :=
  Dense (Ω : Set G) ∧ (∀ x : Ω, ∀ i, 0 < t i x.val) ∧
  (∀ x : Ω, W x = Real.exp (q x.val) * ∏ i, (t i x.val) ^ a i) ∧
  ∀ (x : Ω) (v : TangentSpace II x),
    l * (A₀ x.val ![v,J x.val v] - A x.val ![v,J x.val v]) =
      ricciFormAt (h.restrictOpen Ω) x v (J x v) -
        localDdc (fun z => Real.log (W z)) x v (J x v)

/-- Use the section law on the dense open and extend the smooth
identity, with all signs of the discrepancy coefficients retained. -/
def OpenAffine (Ω : TopologicalSpace.Opens G) (W : Ω → ℝ)
    (h : SmoothRiemannianMetric II G) (A A₀ : Form E G 2)
    (t : ι → Sc) (χ : ι → Form E G 2) (a : ι → ℝ) (q : Sc) (l : ℝ) : Prop :=
  (∀ i, SectionLaw (t i) (χ i)) → OpenStepVolume Ω W h A A₀ t a q l →
  ∀ x v, l * (A₀ x ![v,J x v] - A x ![v,J x v]) =
    ricciFormAt h x v (J x v) - localDdc q x v (J x v) +
      ∑ i, a i * χ i x ![v,J x v]

end MMPCheck.Projective
end
