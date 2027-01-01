/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialDensityInputs
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAmbientMargin

/-! # Comparing the marked map with the initial projective class -/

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

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
local notation "IU" => 𝓘(ℝ, U)

/-- Choose a positive margin before applying the differential of
the map to the target chart. No injectivity is assumed. -/
def SpatialAmbientMargin (k : SmoothRiemannianMetric IF B) (b : U → B) (P : U → ℝ)
    (x : U) : Prop :=
  ContMDiff IU IF ∞ b → ContDiffAt ℝ 2 P x →
  (∀ v, v ≠ 0 → 0 < nativeDiscLevi P x v) →
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x, ∀ v,
    c * SchwarzPotential.pullbackValue k b y v ≤ nativeDiscLevi P y v

/-- The target metric and ambient potential are tested through the
same chart map Z, with its actual derivative at the given point. -/
def SpatialTargetChart (k : SmoothRiemannianMetric IF B) (b : U → B)
    (P : U → ℝ) (Z : E → U) (x : E) : Prop :=
  ContMDiff IU IF ∞ b → ContDiffAt ℝ 2 P (Z x) →
  (∀ v, v ≠ 0 → 0 < nativeDiscLevi P (Z x) v) →
  (∀ᶠ z in 𝓝 x, ContDiffAt ℂ 2 Z z ∧ ContDiffAt ℝ 2 P (Z z)) →
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ z in 𝓝 x, ∀ v,
    c * SchwarzPotential.pullbackValue k (b ∘ Z) z v ≤ nativeDiscLevi (P ∘ Z) z v

/-- The affine chart returns the actual marking wherever the
denominator is nonzero. Only smoothness in affine coordinates is
required of this return map. -/
def SpatialTargetReturns (a : ℕ) (i : M ⟶ Proj (gradeℂ a))
    (pt : G → (Sℂ ⟶ M)) (f : G → B) : Prop :=
  ∀ l : Fin (a + 1), ∃ b : ({j // j ≠ l} → ℂ) → B,
    ContMDiff 𝓘(ℝ, {j // j ≠ l} → ℂ) IF ∞ b ∧
    ∀ x, i (pt x (IsLocalRing.closedPoint ℂ)) ∈
      Proj.basicOpen (gradeℂ a) (MvPolynomial.X l) → f x = b (schemeRatios i l (pt x))

/-- Compare on the whole compact resolution, including points where
the derivative has a kernel. The constant is chosen before restart. -/
def SpatialOriginComparison.{w} (p : M ⟶ X) (base : X ⟶ Sℂ) (a : ℕ)
    (i : X ⟶ Proj (gradeℂ a)) (pt : G → (Sℂ ⟶ M))
    (Ω : TopologicalSpace.Opens G) (P : Form E G 2)
    (k : SmoothRiemannianMetric IF B) (f : G → B) : Prop :=
  let m := fun y => pt y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (pt y)
  i ≫ baseℂ a = base → (∀ y, pt y ≫ p ≫ base = 𝟙 _) →
  nativeDiscPointSections E m ε → SpatialClassPath.{_,_,w} p base a i pt Ω P 0 1 →
  SpatialTargetReturns (F := F) a (p ≫ i) pt f → ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f →
  ∃ c : ℝ, 0 < c ∧ ∀ x v, c * SchwarzPotential.pullbackValue k f x v ≤ P x ![v,J x v]


end MMPCheck.Projective
end
