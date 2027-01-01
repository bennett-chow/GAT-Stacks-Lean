/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialClockInputs

/-! # Bounded extension and mean inequalities on a physical slice -/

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

/-- A bounded local extension is enough for the powers of the
bounded class. Keep the continuity and higher density inputs visible. -/
def SpatialBoundedGeometry (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (σ μ : Measure Ω) : Prop :=
  ∃ (J₀ : Type) (A : Real.PotentialCover C.inclusion J₀) (m : (Ω → ℝ) → Measure Ω)
    (θ : Measure S), C.HasRegularGeometry σ m A ∧
    (∀ j, ∀ f : Ω → ℝ, (fun z : C.inclusion ⁻¹' A.U j => f z) ∈ A.regular j →
      ContinuousOn f (C.inclusion ⁻¹' A.U j) →
      (∀ y ∈ A.U j, ∃ a b, ∀ᶠ z in comap C.inclusion (𝓝 y), f z ∈ Icc a b) →
      (fun y : A.U j => Real.regularUpper C.inclusion f y) ∈ A.ambient j) ∧
    HasPowerContinuity A.admissible (pushRegularMass C.inclusion m) θ ∧
    HasHigherDensity (μ.map C.inclusion) θ

/-- The same mass and extended class after restricting the local tests. -/
def SpatialInteriorTransfer (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (A : Form E Ω 2) (e : Ω → Module.Basis κ ℂ E) (σ μ : Measure Ω) : Prop :=
  CenteredChart C A e → IsDenseInducing C.inclusion → SpatialBoundedGeometry Ω C σ μ →
    InteriorGeometry Ω C σ μ

/-- Each proper model supplies a neighborhood of the regular point
inside the range. -/
def SpatialModelOpen (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (L : Λ → Real.LeviMean S) (σ : Measure Ω) : Prop :=
  ∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (P : Set (Ω → ℝ)) (m : (Ω → ℝ) → Measure Ω),
    C.HasStokesModel V L σ P m → Topology.IsOpenEmbedding C.inclusion ∧ DenseRange C.inclusion

/-- A smooth potential on the open has a global smooth extension
of its germ at one chosen regular point. -/
def SpatialPointExtension (Ω : TopologicalSpace.Opens G) (u : C^∞⟮I, Ω; ℝ⟯) : Prop :=
  ∀ x : Ω, ∃ w : Sc, ∀ᶠ y in 𝓝 x, w y.val = u y ∧
    ∀ v : E, localDdc w y.val v (J y.val v) = manifoldDdc J u u.contMDiff y ![v,J y v]

/-- Compare with the fixed scale form in a neighborhood, before
choosing the disk. There is no positive global lower bound here. -/
def SpatialPointMargin (Ω : TopologicalSpace.Opens G) (h : SmoothRiemannianMetric I G)
    (g : SmoothRiemannianMetric I Ω) (R : Form E G 2) : Prop :=
  CanonicalKahlerPotential.IsKahler h → IsClosedReal11 R →
  ∀ x : Ω, ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x, ∀ v : E,
    c * R y.val ![v,J y.val v] ≤ g.inner y v v

/-- A smooth positive metric supplies the strict mean test on the
given regular disks, including at time zero. -/
def SpatialSliceMeans (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (h : SmoothRiemannianMetric I G) (g : SmoothRiemannianMetric I Ω)
    (P R : Form E G 2) (A : Form E Ω 2) (u : C^∞⟮I, Ω; ℝ⟯) (V : S → ℝ)
    (L : Λ → Real.LeviMean S) : Prop :=
  Topology.IsOpenEmbedding C.inclusion → CanonicalKahlerPotential.IsKahler h →
  IsClosedReal11 R → SpatialTests Ω C P R L →
  (∀ x : Ω, ∀ v : E, P x.val ![v,J x.val v] = A x ![v,J x v]) →
  CanonicalKahler.Hermitian g → canonicalFundamentalForm g = A + manifoldDdc J _ u.contMDiff →
  (u : Ω → ℝ) = V ∘ C.inclusion →
    ∀ y ∈ range C.inclusion, Real.HasStrictMeans L y V ∧ Real.HasMeanBoundAt L 0 y V


end MMPCheck.Projective
end
