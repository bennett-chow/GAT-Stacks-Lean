/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialInstallInputs
import CentralHorizontal

/-! # From physical slices to the central horizontal estimate -/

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
/-- Read a physical potential in the centered coordinates at a
single clock, including the initial clock. -/
def SpatialSlice (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (e : Ω → Module.Basis κ ℂ E) (A : Form E Ω 2)
    (g : SmoothRiemannianMetric I Ω) (u : Ω → ℝ) : Prop :=
  CenteredChart C A e → (∀ x, (C.background x).IsHermitian) →
  CanonicalKahler.Hermitian g →
  (∃ hu : ContMDiff I 𝓘(ℝ) ∞ u, canonicalFundamentalForm g = A + manifoldDdc J u hu) →
  (∀ x, ContDiffAt ℝ ∞ (u ∘ C.chart x) 0) ∧ ∀ x, (C.spatialMatrix u x).PosDef

/-- Recover the affine equation in one physical reference and the
initial spatial jet without a separate scalar law. -/
def SpatialEquation (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (C : RegularMassChart Ω S n) (H : Ω → Matrix κ κ ℂ)
    (e : Ω → Module.Basis κ ℂ E) (A χ : Form E Ω 2)
    (h : SmoothRiemannianMetric I G) (W : Ω → ℝ) (σ : Measure Ω) (b : ℝ)
    (φ d : ℝ → Ω → ℝ) (Q : ℝ → SmoothRiemannianMetric I Ω) : Prop :=
  let K := fun x : Ω => kltCoefficient (e x) h x.val / 2 ^ n
  let μ := adaptedVolume (h.restrictOpen Ω) W
  CenteredChart C A e → (∀ x, (C.background x).IsHermitian) →
  (∀ t ∈ Ioo 0 b, CenteredChart (C.atTime H t) (A + t • χ) e ∧
    IsClosedReal11 (A + t • χ) ∧ (∀ x, ((C.atTime H t).background x).IsHermitian)) →
  (∀ x, 0 < W x) → Continuous W → Measurable K →
  kahlerVolume (h.restrictOpen Ω) = σ.withDensity (fun x => ENNReal.ofReal (K x)) →
  0 < b → Complex.HasRegularTimes b (Function.uncurry φ) (Function.uncurry d) →
  (∀ t ∈ Ico 0 b, CanonicalKahler.Hermitian (Q t) ∧ ∃ ht : ContMDiff I 𝓘(ℝ) ∞ (φ t),
    canonicalFundamentalForm (Q t) = A + t • χ + manifoldDdc J _ ht) →
  (∀ t ∈ Ioo 0 b, kahlerVolume (Q t) =
    μ.withDensity (fun x => ENNReal.ofReal (Real.exp (d t x / 2)))) →
  C.HasAffineEquation H b (spatialLog Ω e h W) (Function.uncurry φ) (Function.uncurry d) ∧
    (∀ x, ContDiffAt ℝ ∞ (φ 0 ∘ C.chart x) 0) ∧ ∀ x, (C.spatialMatrix (φ 0) x).PosSemidef

/-- A proper horizontal bound with the original time and dimension
factors. The remaining elliptic, disk and geometric inputs are explicit. -/
def SpatialHorizontal [IsIntegral M] [IsIntegral X] (p : M ⟶ X) (base : X ⟶ Sℂ)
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
  let K := fun x : Ω => kltCoefficient (e x) h x.val / 2 ^ n
  let f₀ := f ∘ (Subtype.val : Ω → G)
  0 < T → T < b → Continuous v₀ →
  ComparisonPoles b A χ → CenteredChart C A e →
  (∀ x, (C.background x).PosSemidef) →
  (∀ t ∈ Ico 0 b, IsClosedReal11 (P + t • Y) ∧ IsSemipositive11 (P + t • Y)) →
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
  PositiveStepSolver h →
  (∀ s t : ℝ, s < t → t ∈ Ioo 0 b → ∀ v : S → ℝ, Continuous v →
    (s = 0 ∧ t ≤ T ∧ v = v₀ ∨ 0 < s ∧
      (∀ y ∈ range C.inclusion, Real.HasStrictMeans (L s) y v) ∧
      (∀ x, ContDiffAt ℝ ∞ ((v ∘ C.inclusion) ∘ C.chart x) 0)) →
    SpatialLocal Ω (C.atTime H t) (L t) h P Y D a q s t v) →
  CanonicalKahlerPotential.IsKahler k →
  ∀ (K₀ a₀ : ℝ), 0 ≤ K₀ → TargetCurvatureBound k K₀ → 0 < a₀ →
  ∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (P₀ : ℝ → Set (Ω → ℝ)) (m₀ : ℝ → (Ω → ℝ) → Measure Ω)
    (φ w : ℝ → Ω → ℝ) (Q : ℝ → SmoothRiemannianMetric I Ω),
    (∀ t ∈ Ioo 0 b, (C.atTime H t).HasStokesModel V (L t) σ (P₀ t) (m₀ t)) →
    φ 0 = v₀ ∘ C.inclusion → TendstoUniformly φ (φ 0) (𝓝[>] 0) →
    Complex.HasRegularTimes b (Function.uncurry φ) (Function.uncurry w) →
    (∃ M, ∀ s ∈ Ico 0 b, ∀ x, |φ s x| ≤ M) →
    (∀ᵐ x ∂μ, ConcaveOn ℝ (Ioo 0 b) (fun s => φ s x - 2 * n * s * Real.log s)) →
    C.HasRecentering → (∀ x, ((C.atTime H (2 * T)).background x).PosSemidef) →
    (∃ pole, C.IsChartPole pole) →
    (∀ s ∈ Ioc 0 T, ∃ u : S → ℝ, Continuous u ∧ φ s = u ∘ C.inclusion ∧
      ∀ y ∈ range C.inclusion, Real.HasStrictMeans (L s) y u) →
    (∃ p₀ : Λ → ℝ, (∀ s ∈ Ioc 0 T, L s = fun i => { L T i with
      background := (1 - s / T) * p₀ i + s / T * (L T i).background }) ∧
      ∀ y ∈ range C.inclusion,
        Real.HasMeanBoundAt (fun i => { L T i with background := p₀ i }) 0 y v₀) →
    (∀ t ∈ Ico 0 b, CanonicalKahler.Hermitian (Q t) ∧ ∃ ht : ContMDiff I 𝓘(ℝ) ∞ (φ t),
      canonicalFundamentalForm (Q t) = A + t • χ + manifoldDdc J _ ht) →
    (∀ t ∈ Ioo 0 b, kahlerVolume (Q t) =
      μ.withDensity (fun x => ENNReal.ofReal (Real.exp (w t x / 2)))) →
    (∀ x v, a₀ * k.inner (f₀ x) (mfderiv I IF f₀ x v) (mfderiv I IF f₀ x v) ≤
      (Q 0).inner x v v) →
    ∀ t ∈ Ioc 0 T, 2 * K₀ * t < a₀ / Module.finrank ℝ E →
    ∀ x v, (a₀ / Module.finrank ℝ E - 2 * K₀ * t) *
      k.inner (f₀ x) (mfderiv I IF f₀ x v) (mfderiv I IF f₀ x v) ≤ (Q t).inner x v v


end MMPCheck.Projective
end
