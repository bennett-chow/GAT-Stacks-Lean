/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialStartInputs
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointderiv
import RicciFlow.Geometry.Manifold.IntrinsicCompletionMarking

/-! # Horizontal estimates on the entire regular locus -/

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

open DifferentialGeometry.Geometry.Riemannian
open scoped NNReal

variable {V : Type*} [TopologicalSpace V] [ChartedSpace E V]
  [IsManifold 𝓘(ℂ, E) ∞ V]

/-- A differential isometry of the equal-dimensional comparison
spaces is onto on each tangent space. -/
def SpatialTangentOnto (j : G → V) (r : SmoothRiemannianMetric I G)
    (g : SmoothRiemannianMetric I V) : Prop :=
  nativeDiscPointIsometry r g j → ∀ x, Function.Surjective (mfderiv I I j x)

/-- One uniform comparison gives a reference metric on the labels,
a bound on the full regular tangent bundle and both versions of the
ambient distance bound. No equality of open and global distances
is used. -/
def SpatialRegularDistance (j : G → V) (r : ℝ → SmoothRiemannianMetric I G)
    (g : ℝ → SmoothRiemannianMetric I V) (k : SmoothRiemannianMetric IF B)
    (l : G → B) (f : V → B) : Prop :=
  ContMDiff I I ∞ j → DenseRange j → ContMDiff I IF ∞ f → l = f ∘ j →
  (∀ x, Function.Injective (mfderiv I IF l x)) →
  (∀ᶠ t in 𝓝[>] (0 : ℝ), nativeDiscPointIsometry (r t) (g t) j) →
  (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x v,
    δ * SchwarzPotential.pullbackValue k l x v ≤ (r t).inner x v v) →
  (∃ (H : SmoothRiemannianMetric I G) (δ : ℝ), 0 < δ ∧
    (∀ x v, H.inner x v v = SchwarzPotential.pullbackValue k l x v) ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x v, δ * H.inner x v v ≤ (r t).inner x v v) ∧
  ∃ L : ℝ≥0, 0 < L ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
    (∀ x v, SchwarzPotential.pullbackValue k f x v ≤ (L : ℝ) ^ 2 * (g t).inner x v v) ∧
    (∀ x y, riemannianEDistOf k (f x) (f y) ≤ L * riemannianEDistOf (g t) x y) ∧
    ∀ x y, (riemannianEDistOf k (f x) (f y)).toReal ≤
      L * (riemannianEDistOf (g t) x y).toReal


end MMPCheck.Projective
end
