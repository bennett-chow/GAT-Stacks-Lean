/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialStepsInputs
import SpatialLawInputs

/-! # A single compact family for the scalar and metric schemes -/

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

/-- One fixed step with a bounded regularization of the old value.
The last implication isolates the local estimates which can be
established after obtaining the global scalar bound. -/
def SpatialApproximants (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (L : Λ → Real.LeviMean S) (h : SmoothRiemannianMetric I G) (k : SmoothRiemannianMetric IF B)
    (f : G → B) (P Y : Form E G 2) {ι : Type*} [Fintype ι] (D : ι → Sc) (a : ι → ℝ)
    (q : Sc) (s t : ℝ) (v : S → ℝ) : Prop :=
  let l := (2 * (t - s))⁻¹
  ∃ (V : ℕ → S → ℝ) (δ : ℕ → ℝ) (g : ℕ → SmoothRiemannianMetric I G) (u r : ℕ → Sc),
    (∀ j, δ j ∈ Ioo (0 : ℝ) 1) ∧ Tendsto δ atTop (𝓝 0) ∧
    (∃ B : ℝ, ∀ j x, |r j x| ≤ B) ∧
    (∀ x : Ω, Tendsto (fun j => r j x.val) atTop (𝓝 (v (C.inclusion x)))) ∧
    (∀ j, CanonicalKahlerPotential.IsKahler (g j)) ∧
    (∀ j, canonicalFundamentalForm (g j) =
      (P + t • Y + δ j • canonicalFundamentalForm h) + manifoldDdc J (u j) (u j).contMDiff) ∧
    (∀ j, kahlerVolume (g j) = (kahlerVolume h).withDensity (fun x =>
      ENNReal.ofReal (Real.exp (smoothExponent D a (δ j) l q (u j) (r j) x)))) ∧
    (∀ j x v, -(δ j * SchwarzPotential.pullbackValue k f x v) ≤
      (P + s • Y) x ![v, J x v] + δ j * canonicalFundamentalForm h x ![v, J x v] +
        localDdc (r j) x v (J x v)) ∧
    (∀ j, ∀ x : Ω, u j x.val = V j (C.inclusion x)) ∧
    ((∃ B : ℝ, ∀ j x, |u j x| ≤ B) → SpatialPatches Ω C L V)

/-- Obtain the scalar approximation for every smooth strict input,
the initial entry and the metric input at every step with a regular
old solution. The horizon b is open and the observed end T is proper. -/
def SpatialScheme [IsIntegral M] [IsIntegral X] (p : M ⟶ X) (base : X ⟶ Sℂ)
    (b₀ b₁ : ℕ) (j : M ⟶ Proj (gradeℂ b₀)) (i : X ⟶ Proj (gradeℂ b₁))
    (pt : G → (Sℂ ⟶ M)) {ι : Type*} [Fintype ι] (z : ι → M) (d : ℕ)
    (h : SmoothRiemannianMetric I G) (P Y : Form E G 2) (D : ι → Sc) (a : ι → ℝ)
    (q : Sc) (k : SmoothRiemannianMetric IF B) (f : G → B)
    (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω] (W : Ω → ℝ)
    (C : RegularMassChart Ω S n)
    (H : Ω → Matrix κ κ ℂ) (e : Ω → Module.Basis κ ℂ E) (A χ : Form E Ω 2)
    (L : ℝ → Λ → Real.LeviMean S) (σ : Measure Ω) (b T : ℝ) (v₀ : S → ℝ) : Prop :=
  let m := fun y => pt y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (pt y)
  let μ := adaptedVolume (h.restrictOpen Ω) W
  let R := spatialLog Ω e h W
  let K := fun x : Ω => kltCoefficient (e x) h x.val / 2 ^ n
  let f₀ := f ∘ (Subtype.val : Ω → G)
  T < b → Continuous v₀ →
  IsClosedImmersion j → IsClosedImmersion i → j ≫ baseℂ b₀ = p ≫ base → i ≫ baseℂ b₁ = base →
  (∀ x, IsIntegrallyClosed (X.presheaf.stalk x)) →
  Order.krullDim X = ↑(d + 2 : ℕ) → ResolutionCoordinates p z (d + 2) →
  (∀ y, pt y ≫ p ≫ base = 𝟙 _) → nativeDiscPointSections E m ε →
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
    nativeDiscPointAmbient (gradeℂ b₁) (p ≫ i) MvPolynomial.X (MvPolynomial.isHomogeneous_X ℂ)
      m ε (P + t • Y) ∧ InteriorGeometry Ω (C.atTime H t) σ μ ∧
    ∃ c : ℝ, 0 < c ∧ ∀ x v,
      c * SchwarzPotential.pullbackValue k f x v ≤ (P + t • Y) x ![v, J x v]) →
  (∀ s t : ℝ, s < t → t ∈ Ioo 0 b → ∀ v : S → ℝ, Continuous v →
    (s = 0 ∧ t ≤ T ∧ v = v₀ ∨ 0 < s ∧
      (∀ y ∈ range C.inclusion, Real.HasStrictMeans (L s) y v) ∧
      (∀ x, ContDiffAt ℝ ∞ ((v ∘ C.inclusion) ∘ C.chart x) 0)) →
    SpatialApproximants Ω (C.atTime H t) (L t) h k f P Y D a q s t v) →
  ∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P₀ : ℝ → Set (Ω → ℝ)) (m₀ : ℝ → (Ω → ℝ) → Measure Ω),
    (∀ t ∈ Ioo 0 b, (C.atTime H t).HasStokesModel V (L t) σ (P₀ t) (m₀ t)) →
    C.HasInteriorSteps H b V L σ μ R P₀ m₀ ∧
    (∀ t ∈ Ioc 0 T, (C.atTime H t).HasInteriorApproximation (L t) σ μ t v₀) ∧
    StepSmoothings Ω C H e k f L σ μ T (v₀ ∘ C.inclusion)


end MMPCheck.Projective
end
