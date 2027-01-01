/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialPrescribedInputs
import SpatialAffineMeans

/-! # Lift the prescribed test family by its measured data -/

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

omit [CompactSpace S] in
/-- Compare all data of each test before using proof irrelevance.
This identifies the actual family supplied to the Stokes model. -/
theorem spatial_given_tests {Ω : TopologicalSpace.Opens G} {P Y : Form E G 2}
    (C : RegularMassChart Ω S n) (H : Ω → Matrix κ κ ℂ)
    (d : Λ → SpatialDiskSeed Ω P Y) (ν : Measure Circle)
    (L : ℝ → Λ → Real.LeviMean S) (T : ℝ) : SpatialGivenTests C H d ν L T := by
  intro hi prob inv pos top given
  obtain ⟨L',data,tests,interp⟩ := spatial_affine_means C H d ν T hi prob inv pos top
  have eq : L = L' := by
    funext t i
    obtain ⟨a,b,c,e,f⟩ := given t i
    obtain ⟨a',b',c',e',f'⟩ := data t i
    have e₀ := a.trans a'.symm
    have e₁ := b.trans b'.symm
    have e₂ := c.trans c'.symm
    have e₃ := e.trans e'.symm
    have e₄ := f.trans f'.symm
    generalize L t i = m at e₀ e₁ e₂ e₃ e₄ ⊢
    generalize L' t i = r at e₀ e₁ e₂ e₃ e₄ ⊢
    cases m
    cases r
    dsimp only at e₀ e₁ e₂ e₃ e₄
    subst_vars
    rfl
  subst L'
  refine ⟨tests, fun t => (interp t).trans ?_⟩
  funext i
  rw [(given 0 i).2.2.2.1]


end MMPCheck.Projective
end
