/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialStartInputs
import SpatialDensityInputs

/-! # Restart comparison with the actual terminal metric -/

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


/-- The continuation on the original regular labels uses just the
right trace of the supplied potential. No initial jet or initial
horizontal estimate on the outgoing solution is required. The same
ambient target comparison is used throughout. -/
def SpatialRestartHorizontal.{w} [IsIntegral M] [IsIntegral X] (p : M ⟶ X) (base : X ⟶ Sℂ)
    (b₀ b₁ : ℕ) (j : M ⟶ Proj (gradeℂ b₀)) (i : X ⟶ Proj (gradeℂ b₁))
    (pt : G → (Sℂ ⟶ M)) {ι : Type*} [Fintype ι] (z : ι → M) (d : ℕ)
    (h : SmoothRiemannianMetric I G) (P Y : Form E G 2) (D : ι → Sc) (a : ι → ℝ)
    (q : Sc) (k : SmoothRiemannianMetric IF B) (f : G → B)
    (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω] (W : Ω → ℝ)
    (C : RegularMassChart Ω S n)
    (H : Ω → Matrix κ κ ℂ) (e : Ω → Module.Basis κ ℂ E) (A χ : Form E Ω 2)
    (L : ℝ → Λ → Real.LeviMean S) (σ : Measure Ω) (b T β : ℝ) (v₀ : S → ℝ) : Prop :=
  let m := fun y => pt y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (pt y)
  let μ := adaptedVolume (h.restrictOpen Ω) W
  let K := fun x : Ω => kltCoefficient (e x) h x.val / 2 ^ n
  let f₀ := f ∘ (Subtype.val : Ω → G)
  0 < T → 2 * T < b → b < β → Continuous v₀ →
  SpatialOrigin.{_,_,w} (p ≫ base) pt Ω P →
  SpatialClassPath.{_,_,w} p base b₁ i pt Ω P Y b → CenteredChart C A e →
  (∀ x, (C.background x).IsHermitian) →
  IsClosedReal11 P → IsSemipositive11 P →
  IsClosedImmersion j → IsClosedImmersion i → j ≫ baseℂ b₀ = p ≫ base → i ≫ baseℂ b₁ = base →
  (∀ x, IsIntegrallyClosed (X.presheaf.stalk x)) →
  Order.krullDim X = ↑(d + 2 : ℕ) → ResolutionCoordinates p z (d + 2) →
  (∀ y, pt y ≫ p ≫ base = 𝟙 _) → Function.Injective pt →
  nativeDiscPointImmersion (gradeℂ b₀) j MvPolynomial.X (MvPolynomial.isHomogeneous_X ℂ) E m ε →
  n = d + 2 → CanonicalKahlerPotential.IsKahler h →
  (∀ y i, 0 < D i y ↔ ¬ z i ⤳ m y) → nativeDiscPointAxes E (fun y i => D i y) →
  (∀ i, -1 < a i) → Dense (Ω : Set G) → (∀ x : Ω, ∀ i, 0 < D i x.val) →
  (∀ x : Ω, W x = Real.exp (q x.val) * ∏ i, (D i x.val) ^ a i) →
  ∀ hW : ContMDiff I 𝓘(ℝ) ∞ (fun x => Real.log (W x)),
  (∀ x v w, ((-(1 / 2 : ℝ)) • χ + manifoldDdc J _ hW) x ![v, w] =
    ricciFormAt (h.restrictOpen Ω) x v w) →
  ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f → (∀ x, Function.Injective (mfderiv I IF f₀ x)) →
  Measurable K →
  kahlerVolume (h.restrictOpen Ω) = σ.withDensity (fun x => ENNReal.ofReal (K x)) →
  (∀ t ∈ Ico 0 b, ∀ x : Ω, ∀ v : E, (P + t • Y) x.val ![v, J x.val v] =
    (A + t • χ) x ![v, J x v]) →
  (∀ t ∈ Ioo 0 b, CenteredChart (C.atTime H t) (A + t • χ) e ∧
    IsClosedReal11 (A + t • χ) ∧ (∀ x, ((C.atTime H t).background x).IsHermitian) ∧
    SpatialClassGeometry Ω (C.atTime H t) σ (P + t • Y)) →
  ∀ (seeds : Λ → SpatialDiskSeed Ω P Y) (ν : Measure Circle),
  IsProbabilityMeasure ν → ν.IsMulRightInvariant → SpatialGivenMeans C seeds ν L T →
  CanonicalKahlerPotential.IsKahler k →
  ∀ (K₀ a₀ : ℝ), 0 ≤ K₀ → TargetCurvatureBound k K₀ → 0 < a₀ →
  (∀ x v, a₀ * SchwarzPotential.pullbackValue k f x v ≤ P x ![v,J x v]) →
  ∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (P₀ : ℝ → Set (Ω → ℝ)) (m₀ : ℝ → (Ω → ℝ) → Measure Ω)
    (φ : ℝ → C^∞⟮I, Ω; ℝ⟯) (Q : ℝ → SmoothRiemannianMetric I Ω),
    (∀ t ∈ Ioo 0 b, (C.atTime H t).HasStokesModel V (L t) σ (P₀ t) (m₀ t)) →
    PositiveSolution β A χ μ φ Q →
    (∀ s ∈ Ioc 0 T, ∃ u : S → ℝ, Continuous u ∧ (φ s : Ω → ℝ) = u ∘ C.inclusion) →
    ∀ (H₀ g₀ : SmoothRiemannianMetric I Ω) (m₁ : Ω → ℝ) (τ : Form E Ω 2) (r c C₀ : ℝ),
    TerminalData H₀ g₀ m₁ (v₀ ∘ C.inclusion) A τ r c C₀ →
    (∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, |φ t x - v₀ (C.inclusion x)| ≤ ε t) →
    (∀ t ∈ Ioc 0 T, 2 * K₀ * t < c * a₀ / Module.finrank ℝ E →
      ∀ x v, (c * a₀ / Module.finrank ℝ E - 2 * K₀ * t) *
        SchwarzPotential.pullbackValue k f₀ x v ≤ (Q t).inner x v v) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x v,
      δ * SchwarzPotential.pullbackValue k f₀ x v ≤ (Q t).inner x v v


end MMPCheck.Projective
end
