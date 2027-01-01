/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import PhysicalWeight
import RicciFlow.Analysis.Complex.CanonicalPotentialReferenceVolumeRicci
import RicciFlow.Analysis.Complex.CompactFormDomination

/-! # The section law off the zeros controls the whole resolution -/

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
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "I" => 𝓘(ℝ, E)
local notation "vol" => riemannianVolumeMeasure I G


open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open FCapacityReferenceVolumeRicci

/-- The squared norm has its curvature law only where it is positive.
No value or derivative of log t is required on the zero set. -/
def SectionLaw (t : C^∞⟮I, G; ℝ⟯) (χ : Form E G 2) : Prop :=
  IsClosedReal11 χ ∧ (∀ x, 0 ≤ t x) ∧
    ∀ x, 0 < t x → ∀ v, localDdc (fun y => Real.log (t y)) x v (J x v) =
      -χ x ![v, J x v]

/-- The signed regularization estimate is pointwise and keeps the
weight. It does not require a bound on the unregularized density. -/
def SectionRegularization (t : C^∞⟮I, G; ℝ⟯) (χ : Form E G 2) : Prop :=
  SectionLaw t χ →
  ∀ (δ : ℝ), 0 < δ → ∀ x v,
    δ / (δ + t x) * χ x ![v,J x v] ≤
      χ x ![v,J x v] + localDdc (fun y => Real.log (δ + t y)) x v (J x v)

/-- One constant for all positive regularization scales bounds both
the signed curvature from below and the height Hessian from above. -/
def SectionBounds (h : SmoothRiemannianMetric I G)
    (t : C^∞⟮I, G; ℝ⟯) (χ : Form E G 2) : Prop :=
  CanonicalKahlerPotential.IsKahler h → SectionLaw t χ →
  let H := canonicalFundamentalForm h
  ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
    (∀ x v, -(C * (δ / (δ + t x)) * H x ![v,J x v]) ≤
      χ x ![v,J x v] + localDdc (fun y => Real.log (δ + t y)) x v (J x v)) ∧
    ∀ ψ : C^∞⟮I, G; ℝ⟯, (∀ x, ψ x = 1 + sectionHeight δ (t x)) →
      IsSemipositive11 (C • H - manifoldDdc J ψ ψ.contMDiff)

end MMPCheck.Projective
end
