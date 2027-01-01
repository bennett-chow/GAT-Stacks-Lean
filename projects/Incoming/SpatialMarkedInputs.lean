/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialTargetInputs
import CompositeImmersion
import RetainedImmersion

/-! # The marked map in projective coordinates -/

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

/-- Inverse affine coordinates of the target realization. Each
map has domain the entire standard affine chart. -/
def SpatialAffineCharts (a : ℕ)
    (e : Projectivization ℂ (Fin (a + 1) → ℂ) → B) : Prop :=
  ∀ l : Fin (a + 1), ∃ b : ({j // j ≠ l} → ℂ) → B,
    ContMDiff 𝓘(ℂ, {j // j ≠ l} → ℂ) 𝓘(ℂ, F) ∞ b ∧
    (∀ z, Function.Injective (mfderiv 𝓘(ℝ, {j // j ≠ l} → ℂ) IF b z)) ∧
    ∀ p : Projectivization ℂ (Fin (a + 1) → ℂ),
      p.rep l ≠ 0 → e p = b (affineRatios l p.rep)

/-- Standard projective coordinates give holomorphicity on the
whole source and real tangent injectivity on the chosen open. -/
def SpatialMarkedMap (p : M ⟶ X) (base : X ⟶ Sℂ) (d a : ℕ)
    (j : M ⟶ Proj (gradeℂ d)) (i : X ⟶ Proj (gradeℂ a))
    (pt : G → (Sℂ ⟶ M)) (Ω : TopologicalSpace.Opens G)
    (l : G → Projectivization ℂ (Fin (a + 1) → ℂ))
    (e : Projectivization ℂ (Fin (a + 1) → ℂ) → B) : Prop :=
  let m := fun y => pt y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (pt y)
  j ≫ baseℂ d = p ≫ base → i ≫ baseℂ a = base → (∀ y, pt y ≫ p ≫ base = 𝟙 _) →
  Function.Injective pt →
  nativeDiscPointImmersion (gradeℂ d) j MvPolynomial.X (MvPolynomial.isHomogeneous_X ℂ) E m ε →
  (∀ y : Ω, ∃ V : X.Opens, p (m y.val) ∈ V ∧ IsIso (p ∣_ V)) →
  (∀ y, ∀ g : MvPolynomial (Fin (a + 1)) ℂ, g.IsHomogeneous 1 →
    (g ∈ ((p ≫ i) (m y)).asHomogeneousIdeal ↔ MvPolynomial.eval (l y).rep g = 0)) →
  SpatialAffineCharts (F := F) a e →
    SpatialTargetReturns (F := F) a (p ≫ i) pt (e ∘ l) ∧
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ (e ∘ l) ∧
    ∀ x, Function.Injective (mfderiv I IF ((e ∘ l) ∘ (Subtype.val : Ω → G)) x)


end MMPCheck.Projective
end
