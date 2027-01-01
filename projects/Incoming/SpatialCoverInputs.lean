/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialProjectiveInputs
import ResolutionOpenPole
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointchartsplit

/-! # The strict pole for an actual ambient cover -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "IF" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open MixedTrace
open ComplexManifold.PotentialCurrent
open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow

open scoped Matrix ComplexOrder

local notation "n" => Module.finrank ℂ E
local notation "κ" => Fin n

variable {S : Type*}
private local instance (Ω : TopologicalSpace.Opens G) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens G) : BorelSpace Ω := ⟨rfl⟩


open CategoryTheory AlgebraicGeometry HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "gradeℂ" => (fun b : ℕ => MvPolynomial.homogeneousSubmodule (Fin (b + 1)) ℂ)
local notation "baseℂ" => (fun b : ℕ =>
  Proj.toSpecZero (gradeℂ b) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants b)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {M X : Scheme.{0}}

open DifferentialGeometry.DifferentialForm (pullback)
local notation "Met" => SmoothRiemannianMetric I G
local notation "Op" => TopologicalSpace.Opens G

open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates

/-- Use the given over-points, ordinary topology, cover and closed
form. The open may be smaller than the full isomorphism locus. -/
def SpatialCoverPole (s : X ⟶ Sℂ) (p : M ⟶ X) (b₀ b₁ : ℕ)
    (j : M ⟶ Proj (grading b₀)) (i : X ⟶ Proj (grading b₁))
    (r : G → (Sℂ ⟶ M)) (h : Met) : Prop :=
  j ≫ projectiveBase b₀ = p ≫ s → i ≫ projectiveBase b₁ = s →
  Function.Injective r → (∀ y, r y ≫ p ≫ s = 𝟙 _) →
  let m := fun y => r y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (r y)
  nativeDiscPointImmersion (grading b₀) j MvPolynomial.X
    (MvPolynomial.isHomogeneous_X ℂ) E m ε →
  CanonicalKahlerPotential.IsKahler h →
  ∀ f : OverPoint s → Projectivization ℂ (Fin (b₁ + 1) → ℂ),
    (∀ (y : OverPoint s) (g : MvPolynomial (Fin (b₁ + 1)) ℂ), g.IsHomogeneous 1 →
      (g ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        MvPolynomial.eval (f y).rep g = 0)) →
    letI := ordinaryTopology s
    ∀ q : G → OverPoint s, (∀ y, (q y).val = r y ≫ p) → Continuous q →
    ∀ {ι : Type*} (A : KahlerCover (fun y => (f y).rep) ι) (D : Form E G 2),
      ModelsCover A q D →
      nativeDiscPointAmbient (grading b₁) (p ≫ i) MvPolynomial.X
        (MvPolynomial.isHomogeneous_X ℂ) m ε D ∧
      (∀ y, SemiposAt D y) ∧
      ∀ (V : X.Opens) (Ω : Op), (∀ t ∈ V, ∃ O : X.Opens, t ∈ O ∧ IsIso (p ∣_ O)) →
        (∀ y, y ∈ Ω ↔ p (m y) ∈ V) → Nonempty Ω → SpatialStrictPole Ω h D


end MMPCheck.Projective
end
