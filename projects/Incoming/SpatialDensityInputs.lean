/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialMomentInputs
import ProjectiveJacobian
import JacobianPositive

/-! # Higher integrability for the given projective background -/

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


/-- Extract the positive Gram representation from the Kähler cover
at a single proper clock. -/
def SpatialCoverGram.{w} (p : M ⟶ X) (base : X ⟶ Sℂ)
    (b₁ : ℕ) (i : X ⟶ Proj (gradeℂ b₁)) (pt : G → (Sℂ ⟶ M))
    (Ω : Op) (h : Met) (P Y : Form E G 2) (b T : ℝ) : Prop :=
  let m := fun y => pt y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (pt y)
  i ≫ baseℂ b₁ = base → (∀ y, pt y ≫ p ≫ base = 𝟙 _) →
  nativeDiscPointSections E m ε → CanonicalKahlerPotential.IsKahler h →
  SpatialClassPath.{_,_,w} p base b₁ i pt Ω P Y b → T ∈ Ioo 0 b →
    IsClosedReal11 (P + T • Y) ∧ AmbientGram E (ambientJacobian h (P + T • Y))

/-- Strict positivity where the given map is immersive. -/
def SpatialPositiveOpen (Ω : Op) (R : Form E G 2)
    (k : SmoothRiemannianMetric IF B) (f : G → B) : Prop :=
  ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f →
  (∀ x, Function.Injective (mfderiv I IF (f ∘ (Subtype.val : Ω → G)) x)) →
  (∃ c : ℝ, 0 < c ∧ ∀ x v, c * SchwarzPotential.pullbackValue k f x v ≤
    R x ![v,J x v]) → ∀ x : Ω, PosAt R x.val

/-- The top power of one given positive class is the common
reference measure in the bounded continuity theorem. -/
def SpatialDensityOnModel.{w} (p : M ⟶ X) (base : X ⟶ Sℂ)
    (b₁ : ℕ) (i : X ⟶ Proj (gradeℂ b₁)) (pt : G → (Sℂ ⟶ M))
    {ι : Type*} [Fintype ι] (Ω : Op) [SigmaCompactSpace Ω] (h : Met)
    (P Y : Form E G 2) (D : ι → Sc) (a : ι → ℝ) (q : Sc) (W : Ω → ℝ) (d : ℕ)
    (k : SmoothRiemannianMetric IF B) (f : G → B) (l : Ω → S) (b T : ℝ) : Prop :=
  let m := fun y => pt y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (pt y)
  i ≫ baseℂ b₁ = base → (∀ y, pt y ≫ p ≫ base = 𝟙 _) →
  nativeDiscPointSections E m ε → CanonicalKahlerPotential.IsKahler h →
  SpatialClassPath.{_,_,w} p base b₁ i pt Ω P Y b → T ∈ Ioo 0 b →
  n = d + 2 → nativeDiscPointAxes E (fun y i => D i y) → (∀ i, -1 < a i) →
  Dense (Ω : Set G) → (∀ x : Ω, ∀ i, 0 < D i x.val) →
  (∀ x : Ω, W x = Real.exp (q x.val) * ∏ i, (D i x.val) ^ a i) →
  ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f →
  (∀ x, Function.Injective (mfderiv I IF (f ∘ (Subtype.val : Ω → G)) x)) →
  (∃ c : ℝ, 0 < c ∧ ∀ x v, c * SchwarzPotential.pullbackValue k f x v ≤
    (P + T • Y) x ![v,J x v]) → MeasurableEmbedding l →
  ∃ g : SmoothRiemannianMetric I Ω,
    (∀ x : Ω, ∀ v w : E, g.inner x v w = (P + T • Y) x.val ![v,J x.val w]) ∧
    HasHigherDensity ((adaptedVolume (h.restrictOpen Ω) W).map l) ((kahlerVolume g).map l)

/-- Keep the regular class, bounded local extension and continuity
for a smooth reference top power. No integrability of the adapted
measure is included. Only the diagonal of the reference is used. -/
def SpatialClassGeometry (Ω : Op) [SigmaCompactSpace Ω] (C : RegularMassChart Ω S n)
    (σ : Measure Ω) (R : Form E G 2) : Prop :=
  ∃ (J₀ : Type) (A : Real.PotentialCover C.inclusion J₀) (m : (Ω → ℝ) → Measure Ω)
    (g : SmoothRiemannianMetric I Ω),
    (∀ x : Ω, ∀ v : E, g.inner x v v = R x.val ![v,J x.val v]) ∧
    C.HasRegularGeometry σ m A ∧
    (∀ j, ∀ f : Ω → ℝ, (fun z : C.inclusion ⁻¹' A.U j => f z) ∈ A.regular j →
      ContinuousOn f (C.inclusion ⁻¹' A.U j) →
      (∀ y ∈ A.U j, ∃ a b, ∀ᶠ z in comap C.inclusion (𝓝 y), f z ∈ Icc a b) →
      (fun y : A.U j => Real.regularUpper C.inclusion f y) ∈ A.ambient j) ∧
    HasPowerContinuity A.admissible (pushRegularMass C.inclusion m)
      ((kahlerVolume g).map C.inclusion)

/-- Use the same reference for every member of the chart family,
with no change of the adapted measure or inclusion. -/
def SpatialClassTransfer (Ω : Op) [SigmaCompactSpace Ω] (C : RegularMassChart Ω S n)
    (σ μ : Measure Ω) (R : Form E G 2) : Prop :=
  (∃ g : SmoothRiemannianMetric I Ω,
    (∀ x : Ω, ∀ v w : E, g.inner x v w = R x.val ![v,J x.val w]) ∧
    HasHigherDensity (μ.map C.inclusion) ((kahlerVolume g).map C.inclusion)) →
  SpatialClassGeometry Ω C σ R → SpatialBoundedGeometry Ω C σ μ

end MMPCheck.Projective
end
