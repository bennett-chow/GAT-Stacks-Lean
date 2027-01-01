/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialMarkingInputs

/-! # Continuity of the given proper slices on the compact model -/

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
local notation "volΩ" => (fun (Ω : Op) (h : Met) =>
  riemannianVolumeMeasure I Ω (SmoothRiemannianMetric.restrictOpen h Ω))

/-- A bounded multiplier can be extended before pushing both
measures forward. There is no ambient smoothness requirement. -/
def SpatialWeightedMap (Ω : Op) (μ : Measure Ω) (θ : Measure S)
    (l : Ω → S) (u : Ω → ℝ) : Prop :=
  MeasurableEmbedding l → HasHigherDensity (μ.map l) θ →
  Measurable u → (∀ x, 0 ≤ u x) → (∃ M, ∀ x, u x ≤ M) →
  HasHigherDensity ((μ.withDensity (fun x => ENNReal.ofReal (u x))).map l) θ

/-- The frame speed gives a bounded multiplier at one proper time.
The continuity criterion is the same one used for implicit steps. -/
def SpatialSliceExtension (Ω : Op) [SigmaCompactSpace Ω]
    (C : RegularMassChart Ω S n) (σ μ : Measure Ω) (R u : Ω → ℝ) : Prop :=
  Topology.IsOpenEmbedding C.inclusion → DenseRange C.inclusion →
  (∀ x, map (C.chart x) (𝓝 0) = 𝓝 x) → InteriorGeometry Ω C σ μ →
  C.HasVolumeFrame σ μ R → (∃ M, ∀ x, |u x| ≤ M) →
  (∀ x, ContDiffAt ℝ ∞ (u ∘ C.chart x) 0) →
  (∀ x, (C.spatialMatrix u x).PosDef) →
  (∃ M, ∀ x, C.volumeSpeed R u x ≤ M) →
  ∃ v : S → ℝ, Continuous v ∧ u = v ∘ C.inclusion

/-- Localize the secant bound to one positive time. -/
def SpatialSpeedCap {U : Type*} (b t d : ℝ) (u : ℝ → U → ℝ) (w : U → ℝ) : Prop :=
  t ∈ Ioo 0 b →
  (∀ x, ConcaveOn ℝ (Ioo 0 b) (fun s => u s x - d * s * Real.log s)) →
  (∀ x, HasDerivAt (fun s => u s x) (w x) t) →
  (∃ M, ∀ s ∈ Icc (t / 2) t, ∀ x, |u s x| ≤ M) →
  ∃ B, ∀ x, w x ≤ B

/-- For each proper time separately derive a continuous representative
on the compact model. No uniform density bound near zero is required. -/
def SpatialProperPath (Ω : Op) [SigmaCompactSpace Ω] (C : RegularMassChart Ω S n)
    (H : Ω → Matrix κ κ ℂ) (e : Ω → Module.Basis κ ℂ E) (A χ : Form E Ω 2)
    (h : Met) (W : Ω → ℝ) (σ : Measure Ω) (b β : ℝ)
    (φ : ℝ → C^∞⟮I, Ω; ℝ⟯) (Q : ℝ → SmoothRiemannianMetric I Ω) : Prop :=
  let K := fun x : Ω => kltCoefficient (e x) h x.val / 2 ^ n
  let μ := adaptedVolume (h.restrictOpen Ω) W
  0 < b → b < β → PositiveSolution β A χ μ φ Q → ComparisonPoles b A χ →
  Topology.IsOpenEmbedding C.inclusion → DenseRange C.inclusion →
  (∀ x, 0 < W x) → Continuous W → Measurable K →
  kahlerVolume (h.restrictOpen Ω) = σ.withDensity (fun x => ENNReal.ofReal (K x)) →
  (∀ t ∈ Ioo 0 b, CenteredChart (C.atTime H t) (A + t • χ) e ∧
    IsClosedReal11 (A + t • χ) ∧ (∀ x, ((C.atTime H t).background x).IsHermitian) ∧
    SpatialBoundedGeometry Ω (C.atTime H t) σ μ) →
  ∀ s ∈ Ioo 0 b, ∃ u : S → ℝ, Continuous u ∧ (φ s : Ω → ℝ) = u ∘ C.inclusion


end MMPCheck.Projective
end
