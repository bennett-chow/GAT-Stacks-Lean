/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialPrescribedInputs
import PositiveConcavity

/-! # Physical times and the separate initial class -/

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

/-- The speed of the given positive solution on its actual proper
clocks. The derivative at the initial clock is never used. -/
def SpatialClockData (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (A χ : Form E Ω 2) (μ : Measure Ω) (φ : ℝ → C^∞⟮I, Ω; ℝ⟯)
    (Q : ℝ → SmoothRiemannianMetric I Ω) (b L : ℝ) : Prop :=
  let F := fun t => (φ t : Ω → ℝ)
  let w := fun t x => deriv (fun s => F s x) t
  0 < b → b < L → PositiveSolution L A χ μ φ Q → ComparisonPoles b A χ →
  TendstoUniformly F (F 0) (𝓝[>] 0) → (∃ M : ℝ, ∀ x, |F 0 x| ≤ M) →
    Complex.HasRegularTimes b (Function.uncurry F) (Function.uncurry w) ∧
    (∃ M, ∀ s ∈ Ico 0 b, ∀ x, |F s x| ≤ M) ∧
    (∀ x, ConcaveOn ℝ (Ioo 0 b) (fun s => F s x - 2 * n * s * Real.log s)) ∧
    (∀ s ∈ Ioo 0 b, kahlerVolume (Q s) =
      μ.withDensity (fun x => ENNReal.ofReal (Real.exp (w s x / 2))))

/-- Semipositivity of the actual form in centered coordinates. -/
def SpatialChartNonneg (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (A : Form E Ω 2) (e : Ω → Module.Basis κ ℂ E) : Prop :=
  CenteredChart C A e → (∀ x, (C.background x).IsHermitian) →
    (∀ x, SemiposAt A x) → ∀ x, (C.background x).PosSemidef

/-- The zero-time pole need only control the initial class. -/
def SpatialChartExhaustion (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (A : Form E Ω 2) (e : Ω → Module.Basis κ ℂ E) (h : SmoothRiemannianMetric I G)
    (P : Form E G 2) : Prop :=
  CenteredChart C A e → (∀ x, (C.background x).IsHermitian) →
  (∀ x : Ω, ∀ v : E, P x.val ![v,J x.val v] = A x ![v,J x v]) →
  SpatialStrictPole Ω h P → ∃ pole, C.IsChartPole pole

/-- At time zero use the separate projective target of the contraction.
The resolution, point labels and comparison open stay fixed. -/
def SpatialOrigin.{w} (s : M ⟶ Sℂ) (pt : G → (Sℂ ⟶ M))
    (Ω : TopologicalSpace.Opens G) (P : Form E G 2) : Prop :=
  ∃ (Z : Scheme.{0}) (p₀ : M ⟶ Z) (s₀ : Z ⟶ Sℂ) (a : ℕ) (i₀ : Z ⟶ Proj (gradeℂ a)),
    IsClosedImmersion i₀ ∧ i₀ ≫ baseℂ a = s₀ ∧ p₀ ≫ s₀ = s ∧
      SpatialClassPath.{_,_,w} p₀ s₀ a i₀ pt Ω P 0 1

/-- A class constant in the auxiliary parameter needs just one
ambient cover. The pole comes from the projective inverse rows. -/
def SpatialOriginPole.{w} (s : M ⟶ Sℂ) (b₀ : ℕ) (j : M ⟶ Proj (gradeℂ b₀))
    (pt : G → (Sℂ ⟶ M)) (Ω : TopologicalSpace.Opens G)
    (h : SmoothRiemannianMetric I G) (P : Form E G 2) : Prop :=
  let m := fun y => pt y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (pt y)
  j ≫ baseℂ b₀ = s → Function.Injective pt → (∀ y, pt y ≫ s = 𝟙 _) →
  nativeDiscPointImmersion (gradeℂ b₀) j MvPolynomial.X (MvPolynomial.isHomogeneous_X ℂ) E m ε →
  CanonicalKahlerPotential.IsKahler h → Nonempty Ω → SpatialOrigin.{_,_,w} s pt Ω P →
    SpatialStrictPole Ω h P


end MMPCheck.Projective
end
