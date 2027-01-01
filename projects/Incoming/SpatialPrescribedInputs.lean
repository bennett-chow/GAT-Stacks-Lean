/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialGeometricInputs
import SpatialMeanInputs
import SpatialCoverInputs

/-! # Actual ambient classes and disk tests for the horizontal bound -/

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

/-- The prescribed class at each positive clock is given by an ambient
Kähler cover. The projective embedding, ordinary topology, labels,
resolution and deleted open are common to all clocks. -/
def SpatialClassPath.{w} (p : M ⟶ X) (base : X ⟶ Sℂ) (b₁ : ℕ) (i : X ⟶ Proj (gradeℂ b₁))
    (pt : G → (Sℂ ⟶ M)) (Ω : TopologicalSpace.Opens G) (P Y : Form E G 2) (b : ℝ) : Prop :=
  (∃ V : X.Opens, (∀ t ∈ V, ∃ O : X.Opens, t ∈ O ∧ IsIso (p ∣_ O)) ∧
    ∀ y, y ∈ Ω ↔ p (pt y (IsLocalRing.closedPoint ℂ)) ∈ V) ∧
  ∃ f : OverPoint base → Projectivization ℂ (Fin (b₁ + 1) → ℂ),
    (∀ (y : OverPoint base) (g : MvPolynomial (Fin (b₁ + 1)) ℂ), g.IsHomogeneous 1 →
      (g ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        MvPolynomial.eval (f y).rep g = 0)) ∧
    letI := ordinaryTopology base
    ∃ q : G → OverPoint base, (∀ y, (q y).val = pt y ≫ p) ∧ Continuous q ∧
      ∀ t ∈ Ioo 0 b, ∃ (ι : Type w) (A : KahlerCover (fun y => (f y).rep) ι),
        ModelsCover A q (P + t • Y)

/-- Identify the tests by their measured data, with no regularity
condition on the extension of a trial outside its own carrier. -/
def SpatialGivenMeans {Ω : TopologicalSpace.Opens G} {P Y : Form E G 2}
    (C : RegularMassChart Ω S n) (d : Λ → SpatialDiskSeed Ω P Y) (ν : Measure Circle)
    (L : ℝ → Λ → Real.LeviMean S) (T : ℝ) : Prop :=
  ∀ t i, (L t i).center = C.inclusion ((d i).γ 0) ∧
    (L t i).carrier = (C.inclusion ∘ (d i).γ) '' Metric.closedBall (0 : ℂ) 1 ∧
    (L t i).μ = ν.map (fun z : Circle => C.inclusion ((d i).γ z)) ∧
    (L t i).background = spatialExcess (d i) ν t ∧
    (L t i).scale = spatialExcess (d i) ν T

/-- Both the lifting and the exact affine interpolation belong to
the original family. No test measure or scale is replaced. -/
def SpatialGivenTests {Ω : TopologicalSpace.Opens G} {P Y : Form E G 2}
    (C : RegularMassChart Ω S n) (H : Ω → Matrix κ κ ℂ)
    (d : Λ → SpatialDiskSeed Ω P Y) (ν : Measure Circle)
    (L : ℝ → Λ → Real.LeviMean S) (T : ℝ) : Prop :=
  Continuous C.inclusion → IsProbabilityMeasure ν → ν.IsMulRightInvariant →
  (∀ y, SemiposAt (P + T • Y) y) → 0 < T → SpatialGivenMeans C d ν L T →
    (∀ t, SpatialTests Ω (C.atTime H t) (P + t • Y) (P + T • Y) (L t)) ∧
    ∀ t, L t = fun i => { L T i with
      background := (1 - t / T) * (L 0 i).background + t / T * (L T i).background }

/-- Supply the midpoint pole, semipositivity, the section charts
and the ambient germs for the same class and map. -/
def SpatialPrescribedClasses.{w} (p : M ⟶ X) (base : X ⟶ Sℂ) (b₀ b₁ : ℕ)
    (j : M ⟶ Proj (gradeℂ b₀)) (i : X ⟶ Proj (gradeℂ b₁)) (pt : G → (Sℂ ⟶ M))
    (Ω : TopologicalSpace.Opens G) (h : SmoothRiemannianMetric I G)
    (P Y : Form E G 2) (b : ℝ) : Prop :=
  let m := fun y => pt y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (pt y)
  j ≫ baseℂ b₀ = p ≫ base → i ≫ baseℂ b₁ = base →
  Function.Injective pt → (∀ y, pt y ≫ p ≫ base = 𝟙 _) →
  nativeDiscPointImmersion (gradeℂ b₀) j MvPolynomial.X (MvPolynomial.isHomogeneous_X ℂ) E m ε →
  CanonicalKahlerPotential.IsKahler h → 0 < b → Nonempty Ω →
  IsClosedReal11 P → IsSemipositive11 P → SpatialClassPath.{_,_,w} p base b₁ i pt Ω P Y b →
    nativeDiscPointSections E m ε ∧ SpatialStrictPole Ω h (P + (b / 2) • Y) ∧
    (∀ t ∈ Ico 0 b, IsClosedReal11 (P + t • Y) ∧ IsSemipositive11 (P + t • Y)) ∧
    ∀ t ∈ Ioo 0 b, nativeDiscPointAmbient (gradeℂ b₁) (p ≫ i) MvPolynomial.X
      (MvPolynomial.isHomogeneous_X ℂ) m ε (P + t • Y)

/-- Horizontal bound with ambient classes and original measured disk
data. The compact solver and Stokes models are still separate inputs. -/
def SpatialPrescribedHorizontal.{w} [IsIntegral M] [IsIntegral X] (p : M ⟶ X) (base : X ⟶ Sℂ)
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
  SpatialClassPath.{_,_,w} p base b₁ i pt Ω P Y b → CenteredChart C A e →
  (∀ x, (C.background x).PosSemidef) →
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
    InteriorGeometry Ω (C.atTime H t) σ μ ∧
    ∃ c : ℝ, 0 < c ∧ ∀ x v,
      c * SchwarzPotential.pullbackValue k f x v ≤ (P + t • Y) x ![v, J x v]) →
  PositiveStepSolver h →
  Continuous C.inclusion →
  ∀ (seeds : Λ → SpatialDiskSeed Ω P Y) (ν : Measure Circle),
  IsProbabilityMeasure ν → ν.IsMulRightInvariant → SpatialGivenMeans C seeds ν L T →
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
    (∀ x, ((C.atTime H (2 * T)).background x).PosSemidef) →
    (∃ pole, C.IsChartPole pole) →
    (∀ s ∈ Ioc 0 T, ∃ u : S → ℝ, Continuous u ∧ φ s = u ∘ C.inclusion ∧
      ∀ y ∈ range C.inclusion, Real.HasStrictMeans (L s) y u) →
    (∀ y ∈ range C.inclusion, Real.HasMeanBoundAt (L 0) 0 y v₀) →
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
