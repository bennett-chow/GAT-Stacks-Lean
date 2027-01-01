/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialSliceInputs
import AmbientMoment
import JacobianVolume
import AdaptedPower

/-! # The two integrability estimates for an outgoing step -/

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

/-- Take the density supplied on the actual open. Its complement
may contain points where all section norms are positive. -/
def SpatialAxisMoment {ι : Type*} [Fintype ι] (Ω : Op) [SigmaCompactSpace Ω]
    (h : Met) (D : ι → Sc) (a : ι → ℝ) (q : Sc) (W : Ω → ℝ) (d : ℕ) : Prop :=
  n = d + 2 → nativeDiscPointAxes E (fun y i => D i y) → (∀ i, -1 < a i) →
  (∀ x : Ω, ∀ i, 0 < D i x.val) →
  (∀ x : Ω, W x = Real.exp (q x.val) * ∏ i, (D i x.val) ^ a i) →
    Measurable W ∧ (∀ x, 0 < W x) ∧ ∃ p : ℝ, 1 < p ∧
      Integrable (fun x => W x ^ p) (riemannianVolumeMeasure I Ω (h.restrictOpen Ω))

/-- Identify the actual metric and the top power on one open.
The denominator in the Jacobian is the real Riemannian volume. -/
def SpatialBackgroundVolume (Ω : Op) [SigmaCompactSpace Ω] (h : Met)
    (R : Form E G 2) : Prop :=
  CanonicalKahlerPotential.IsKahler h → IsClosedReal11 R → (∀ x : Ω, PosAt R x.val) →
  ∃ g : SmoothRiemannianMetric I Ω,
    (∀ x : Ω, ∀ v w : E, g.inner x v w = R x.val ![v,J x.val w]) ∧
    kahlerVolume g = (riemannianVolumeMeasure I Ω (h.restrictOpen Ω)).withDensity
      (fun x => ENNReal.ofReal (ambientJacobian h R x.val))

/-- The denominator moment comes from the projective Jacobian.
Neither an incoming flow nor terminal metric data are arguments. -/
def SpatialMappedMoment (Ω : Op) [SigmaCompactSpace Ω] (h : Met)
    (R : Form E G 2) (W : Ω → ℝ) (l : Ω → S) : Prop :=
  MeasurableEmbedding l → Dense (Ω : Set G) → CanonicalKahlerPotential.IsKahler h →
  IsClosedReal11 R → (∀ x : Ω, PosAt R x.val) → AmbientGram E (ambientJacobian h R) →
  Measurable W → (∀ x, 0 < W x) →
  (∃ p : ℝ, 1 < p ∧ Integrable (fun x => W x ^ p)
    (riemannianVolumeMeasure I Ω (h.restrictOpen Ω))) →
    ∃ g : SmoothRiemannianMetric I Ω,
      (∀ x : Ω, ∀ v w : E, g.inner x v w = R x.val ![v,J x.val w]) ∧
      HasHigherDensity ((adaptedVolume (h.restrictOpen Ω) W).map l) ((kahlerVolume g).map l)


end MMPCheck.Projective
end
