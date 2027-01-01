/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import EquationSmoothing
import ResolutionStep
import CompactAffineVolume
import SpatialBound

/-! # Global lower comparison for a fixed implicit spatial step -/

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

/-- The hypotheses keep all objects on the same compact resolution.
The open density, central chart, scalar steps and their compact metrics
are supplied with their actual identities. Neither a uniform bound on
the new potentials nor any signed Ricci error is assumed. -/
def ResolutionSmoothing [IsIntegral M] [IsIntegral X] (p : M ⟶ X) (s : X ⟶ Sℂ)
    (b₀ b₁ : ℕ) (j : M ⟶ Proj (gradeℂ b₀)) (i : X ⟶ Proj (gradeℂ b₁))
    (pt : G → (Sℂ ⟶ M)) {ι : Type*} [Fintype ι] (z : ι → M) (d : ℕ)
    (h : SmoothRiemannianMetric I G) (A A₀ : Form E G 2) (t : ι → Sc) (a : ι → ℝ)
    (δ : ℕ → ℝ) (g : ℕ → SmoothRiemannianMetric I G) (q : Sc)
    (u r : ℕ → Sc) (l c : ℝ) (k : SmoothRiemannianMetric IF B) (f : G → B)
    (Ω : TopologicalSpace.Opens G) (W : Ω → ℝ) (C : RegularMassChart Ω S n)
    (e : Ω → Module.Basis κ ℂ E) (A' : Form E Ω 2) (V : ℕ → S → ℝ) : Prop :=
  let m := fun y => pt y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (pt y)
  let ν := vol h
  let μ := (ν univ)⁻¹ • ν
  IsClosedImmersion j → IsClosedImmersion i → j ≫ baseℂ b₀ = p ≫ s → i ≫ baseℂ b₁ = s →
  (∀ x, IsIntegrallyClosed (X.presheaf.stalk x)) →
  Order.krullDim X = ↑(d + 2 : ℕ) → ResolutionCoordinates p z (d + 2) →
  (∀ y, pt y ≫ p ≫ s = 𝟙 _) → nativeDiscPointSections E m ε →
  n = d + 2 → CanonicalKahlerPotential.IsKahler h →
  nativeDiscPointAmbient (gradeℂ b₁) (p ≫ i) MvPolynomial.X (MvPolynomial.isHomogeneous_X ℂ)
    m ε A →
  (∀ y i, 0 < t i y ↔ ¬ z i ⤳ m y) → nativeDiscPointAxes E (fun y i => t i y) →
  (∃ U : Set G, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, PosAt A x) →
  (∀ j, δ j ∈ Ioo (0 : ℝ) 1) → Tendsto δ atTop (𝓝 0) →
  HasKltSmoothing μ (fun j => spatialDensity t a q (δ j)) (spatialDensity t a q 0) →
  OpenStepVolume Ω W h A A₀ t a q l →
  0 < l → (∃ R : ℝ, ∀ j x, |r j x| ≤ R) →
  (∀ j, CanonicalKahlerPotential.IsKahler (g j)) →
  (∀ j, canonicalFundamentalForm (g j) =
    (A + δ j • canonicalFundamentalForm h) + manifoldDdc J (u j) (u j).contMDiff) →
  (∀ j, kahlerVolume (g j) = (kahlerVolume h).withDensity
    (fun x => ENNReal.ofReal (Real.exp (smoothExponent t a (δ j) l q (u j) (r j) x)))) →
  0 < c → (∀ x v, c * SchwarzPotential.pullbackValue k f x v ≤ A x ![v, J x v]) →
  (∀ j x v, -(δ j * SchwarzPotential.pullbackValue k f x v) ≤
    A₀ x ![v, J x v] + δ j * canonicalFundamentalForm h x ![v, J x v] +
      localDdc (r j) x v (J x v)) →
  CenteredChart C A' e → (∀ x : Ω, ∀ v : E,
    A x.val ![v, J x.val v] = A' x ![v, J x v]) →
  (∀ j, ∀ x : Ω, u j x.val = V j (C.inclusion x)) →
  MetricSmoothing Ω C e k f V

end MMPCheck.Projective
end
