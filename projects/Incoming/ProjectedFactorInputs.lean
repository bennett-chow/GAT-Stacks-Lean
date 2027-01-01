/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import FactorCharts
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjBranch
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurve

/-! # Tangential rank from the inverse row -/

noncomputable section

open CategoryTheory AlgebraicGeometry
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

/-- Dependence holds in the entry ideal itself, without choosing
a prime component and without any regularity of the evaluation maps. -/
def EntryDependence (A : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [Algebra ℂ A] {K : Type*} [Field K] [Algebra A K]
    [IsFractionRing A K] {l : ℕ} (x : Fin l → K) (n : ℕ) : Prop :=
  (∃ k, x k = 1) → Algebra.trdeg ℂ A ≤ ↑(n + 2) →
  ∀ z : Fin (n + 1) → A, ∃ P : MvPolynomial (Fin (n + 1)) ℂ,
    P ≠ 0 ∧ MvPolynomial.aeval z P ∈ nativeDiscEntryIdeal A x

/-- The exceptional locus is taken for the same projection and the
same family of sections. No hypothesis on a tangent rank or an
intersection number occurs here. -/
def ProjectedFactors {N X : Scheme.{0}} [IsIntegral X] (p : N ⟶ X)
    (Ω : TopologicalSpace.Opens G) {ι : Type*} [Fintype ι]
    (d : ℕ) (h : SmoothRiemannianMetric I G) (A : Form E G 2) (t : ι → Sc) : Prop :=
  Module.finrank ℂ E = d + 2 → CanonicalKahlerPotential.IsKahler h →
  IsSemipositive11 A →
  (∃ (l : ℕ) (x : Fin l → X.functionField), nativeDiscPointCurveRow p x) →
  (∀ q, q ∈ Ω ↔ 0 < ∏ i, t i q) →
  (∀ z, nativeDiscProjectedCenter p Ω (fun q i => t i q) A d z) →
  ∀ i, ComponentCharts h A d (t i)

end MMPCheck.Projective
end
