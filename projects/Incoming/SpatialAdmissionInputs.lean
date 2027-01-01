/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialMarkingInputs

/-! # Perturbations and the strict reference for the prescribed disk family -/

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


local notation "Sc" => C^∞⟮I, G; ℝ⟯


variable {Λ : Type*} [TopologicalSpace S] [MeasurableSpace S]
  [T2Space S] [CompactSpace S] [BorelSpace S]

open MeasureTheory.RegularMassChart

open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates

local notation "Met" => SmoothRiemannianMetric I G
local notation "Op" => TopologicalSpace.Opens G
local notation "volΩ" => (fun (Ω : Op) (h : Met) =>
  riemannianVolumeMeasure I Ω (SmoothRiemannianMetric.restrictOpen h Ω))

/-- Extend the same compact test to both ambient spaces. -/
def SpatialCompactTest (Ω : Op) (C : RegularMassChart Ω S n)
    (φ : C^∞⟮I, Ω; ℝ⟯) : Prop :=
  Topology.IsOpenEmbedding C.inclusion → HasCompactSupport (φ : Ω → ℝ) →
  ∃ (w : Sc) (V : S → ℝ), Continuous V ∧ ∀ x : Ω, V (C.inclusion x) = φ x ∧ w x.val = φ x

/-- A single scale works on the support of the perturbation.
The background is only required to be positive on the open set. -/
def SpatialCompactMargin (Ω : Op) [SigmaCompactSpace Ω] (h : Met)
    (A : Form E G 2) (w : Sc) : Prop :=
  CanonicalKahlerPotential.IsKahler h → IsClosedReal11 A → (∀ x : Ω, PosAt A x.val) →
  HasCompactSupport (fun x : Ω => w x.val) →
  ∃ δ : ℝ, 0 < δ ∧ ∀ x : Ω, ∀ v : E,
    0 ≤ A x.val ![v,J x.val v] + localDdc (δ • w) x.val v (J x.val v)

/-- The actual tests, including those with large carriers. -/
def SpatialAllTests {Ω : Op} {P Y : Form E G 2} (C : RegularMassChart Ω S n)
    (d : Λ → SpatialDiskSeed Ω P Y) (ν : Measure Circle)
    (L : ℝ → Λ → Real.LeviMean S) (T : ℝ) : Prop :=
  Continuous C.inclusion → IsProbabilityMeasure ν → ν.IsMulRightInvariant →
  (∀ y, SemiposAt (P + T • Y) y) → SpatialGivenMeans C d ν L T →
  ∀ t i, (L t i).carrier ⊆ range C.inclusion ∧
    LiftedSpatialTest Ω C (P + t • Y) (P + T • Y) (L t i)

/-- Zero is strict near each regular center. Compactly supported
perturbations have a common positive scale for the entire disk family. -/
def SpatialAdmission (Ω : Op) [SigmaCompactSpace Ω] (C : RegularMassChart Ω S n)
    (h : Met) (A R : Form E G 2) (L : Λ → Real.LeviMean S) (D : Set (Ω → ℝ)) : Prop :=
  Topology.IsOpenEmbedding C.inclusion → CanonicalKahlerPotential.IsKahler h →
  IsClosedReal11 A → (∀ x : Ω, PosAt A x.val) → IsClosedReal11 R →
  (∀ i, (L i).carrier ⊆ range C.inclusion ∧ LiftedSpatialTest Ω C A R (L i)) →
  Real.IsMeanClass L C.inclusion D →
  (0 : Ω → ℝ) ∈ D ∧
    (∀ φ : C^∞⟮I, Ω; ℝ⟯, HasCompactSupport (φ : Ω → ℝ) →
      ∃ δ : ℝ, And (0 < δ) ((fun x => δ * φ x) ∈ D)) ∧
    ∀ y ∈ range C.inclusion, Real.HasStrictMeans L y (0 : S → ℝ)


end MMPCheck.Projective
end
