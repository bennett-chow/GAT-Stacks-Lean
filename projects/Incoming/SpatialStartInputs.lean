/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialPositiveInputs
import TerminalData

/-! # The incoming terminal metric at the outgoing origin -/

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


/-- Only the positive-time values of the given solution enter its
equations. Use the actual smooth trace and metric at the origin. -/
def SpatialReset (Ω : Op) [SigmaCompactSpace Ω] (A χ : Form E Ω 2) (μ : Measure Ω)
    (φ : ℝ → C^∞⟮I, Ω; ℝ⟯) (Q : ℝ → SmoothRiemannianMetric I Ω) (β : ℝ)
    (u : C^∞⟮I, Ω; ℝ⟯) (g : SmoothRiemannianMetric I Ω) : Prop :=
  PositiveSolution β A χ μ φ Q →
  (∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, |φ t x - u x| ≤ ε t) →
  ∃ (ψ : ℝ → C^∞⟮I, Ω; ℝ⟯) (r : ℝ → SmoothRiemannianMetric I Ω),
    ψ 0 = u ∧ r 0 = g ∧ (∀ t, t ≠ 0 → ψ t = φ t ∧ r t = Q t) ∧
    PositiveSolution β A χ μ ψ r ∧
    TendstoUniformly (fun t => (ψ t : Ω → ℝ)) (ψ 0) (𝓝[>] 0)

/-- Use the actual terminal metric on the same labels. -/
def SpatialStart (Ω : Op) [SigmaCompactSpace Ω] (A τ : Form E Ω 2)
    (H g : SmoothRiemannianMetric I Ω) (m U : Ω → ℝ) (r c C : ℝ)
    (P : Form E G 2) (k : SmoothRiemannianMetric IF B) (f : G → B) (a : ℝ) : Prop :=
  let f₀ := f ∘ (Subtype.val : Ω → G)
  TerminalData H g m U A τ r c C → ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f →
  (∀ x : Ω, ∀ v : E, P x.val ![v,J x.val v] = A x ![v,J x v]) →
  (∀ x v, a * SchwarzPotential.pullbackValue k f x v ≤ P x ![v,J x v]) →
  0 < c ∧ CanonicalKahler.Hermitian g ∧
  (∃ u : C^∞⟮I, Ω; ℝ⟯, ⇑u = U ∧ canonicalFundamentalForm g = A + manifoldDdc J _ u.contMDiff) ∧
  ∀ x v, c * a * SchwarzPotential.pullbackValue k f₀ x v ≤ g.inner x v v

/-- Along the affine path there is a separate positive lower
constant at every proper time. No lower constant near b is required. -/
def SpatialTargetFloor (P Y : Form E G 2) (k : SmoothRiemannianMetric IF B) (f : G → B)
    (a b : ℝ) : Prop :=
  0 < a → (∀ x v, a * SchwarzPotential.pullbackValue k f x v ≤ P x ![v,J x v]) →
  (∀ s ∈ Ioo 0 b, IsSemipositive11 (P + s • Y)) →
  ∀ t ∈ Ioo 0 b, ∃ c : ℝ, 0 < c ∧ ∀ x v,
    c * SchwarzPotential.pullbackValue k f x v ≤ (P + t • Y) x ![v,J x v]


end MMPCheck.Projective
end
