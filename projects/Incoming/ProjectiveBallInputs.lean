/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import TwoOpenVolumeInputs
import ProjectiveLabelPoles
import ResolvedCenters

/-! # Ball control on a resolution of the outgoing model -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Riemannian FCapacityCanonicalApproximation
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
open DifferentialGeometry.DifferentialForm (pullback)

/-- The second resolution has an open mapping onto the original labels.
The exact lifted distances, uniform Sobolev constants and one finite
dominating measure all concern a single metric family. -/
def BallData (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (M : Type) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] {S : Type} [TopologicalSpace S]
    (d : ℝ → S → S → ℝ) : Prop :=
  ∃ Ω : TopologicalSpace.Opens M, ConnectedSpace Ω ∧
    ∃ _ : SigmaCompactSpace Ω,
    letI : MeasurableSpace Ω := borel Ω
    letI : BorelSpace Ω := ⟨rfl⟩
    ∃ (c : Ω → S), Continuous c ∧ Function.Surjective c ∧
    ∃ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Ω),
      (∀ t x y, d t (c x) (c y) = (riemannianEDistOf (g t) x y).toReal) ∧
      (∃ ν : Measure Ω, IsFiniteMeasure ν ∧
        ∀ᶠ t in 𝓝[>] (0 : ℝ), riemannianVolumeMeasure 𝓘(ℝ, E) Ω (g t) ≤ ν) ∧
      ∃ C q : ℝ, 0 < C ∧ 1 < q ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), OutgoingSobolev (g t) C q

/-- Each center is a label shared by the intrinsic and the proper distance. -/
def BallCenters (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (M : Type) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] {S : Type} [TopologicalSpace S]
    (d : ℝ → S → S → ℝ) : Prop :=
  BallData E M d →
  ∀ {P Q : Type*} [MetricSpace P] [CompactSpace P] [MetricSpace Q]
    (B : ℝ → Slice.{0} P) (a : ∀ t, S → (B t).space) (b : S → P)
    (D : S → S → ℝ), (∀ x y, dist (b x) (b y) = D x y) →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), Continuous (a t) ∧ DenseRange (a t) ∧
      (∀ x, (B t).map (a t x) = b x) ∧ (∀ x y, dist (a t x) (a t y) = d t x y)) →
  ∀ (j : P → Q), Continuous j → Function.Injective j →
  ∀ (C : ℝ), 0 < C →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x y, dist (j (b x)) (j (b y)) ≤ C * d t x y) →
    PairUpper d D → RegularCenters d D

/-- Only the incoming open has a volume bound in the hypotheses. Construct
the geometric data on the outgoing resolution over the same labels. -/
def ProjectiveBallData [Nontrivial E] (W V N : Type)
    [TopologicalSpace W] [ChartedSpace E W] [IsManifold IC ∞ W] [T2Space W]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold IC ∞ V] [T2Space V]
    [SigmaCompactSpace V] [ConnectedSpace V]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold IC ∞ N] [T2Space N]
    [SigmaCompactSpace N] : Prop :=
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  letI : MeasurableSpace N := borel N
  letI : BorelSpace N := ⟨rfl⟩
  ∀ {R X Y : Scheme.{0}}
    [IsIntegral R] [IsIntegral Y]
    (p : R ⟶ X) (r : X ⟶ Y)
    (sR : R ⟶ Sℂ) (sX : X ⟶ Sℂ) (s : Y ⟶ Sℂ)
    (_ : p ≫ sX = sR) (hr : r ≫ s = sX)
    {a m n : ℕ} (iR : R ⟶ Proj (grading a))
    (i : X ⟶ Proj (grading m)) (j : Y ⟶ Proj (grading n))
    [IsClosedImmersion iR] [IsClosedImmersion i] [IsClosedImmersion j]
    (hiR : iR ≫ projectiveBase a = sR)
    (_ : i ≫ projectiveBase m = sX) (_ : j ≫ projectiveBase n = s)
    (O : Y.Opens) [Nonempty O] [IsIso (r ∣_ O)] [IsIso ((p ≫ r) ∣_ O)],
    letI := ordinaryTopology sR
    letI := ordinaryTopology sX
    letI := ordinaryTopology s
    letI : MeasurableSpace (OverPoint s) := borel _
    letI : T2Space (OverPoint sR) := ordinary_projective_hausdorff sR iR hiR
    let rC := complexPointMap sX s r hr
    let S := {y : OverPoint s | y.val (IsLocalRing.closedPoint ℂ) ∈ O}
    ∀ [ChartedSpace E (OverPoint sR)] [IsManifold IC ∞ (OverPoint sR)]
      [ChartedSpace E S] [IsManifold IC ∞ S] [ConnectedSpace S],
    nativeDiscPointCompatible a iR E (fun z : OverPoint sR => z.val) →
    nativeDiscPointCompatible n j E (fun x : S => x.val.val) →
    ∀ H : SmoothRiemannianMetric II (OverPoint sR), CanonicalKahlerPotential.IsKahler H →
    ∀ (lab : V → OverPoint sX), Continuous lab → ∀ k : S → V,
    (∀ x, rC (lab (k x)) = x.val) →
    nativeDiscPointForward E k → nativeDiscPrincipalRange E (range k) →
    ∀ (f : OverPoint sX → Projectivization ℂ (Fin (m + 1) → ℂ)),
    ∀ (g : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ)),
    (∀ (y : OverPoint sX) (b : MvPolynomial (Fin (m + 1)) ℂ), b.IsHomogeneous 1 →
      (b ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        MvPolynomial.eval (f y).rep b = 0)) →
    (∀ (y : OverPoint s) (b : MvPolynomial (Fin (n + 1)) ℂ), b.IsHomogeneous 1 →
      (b ∈ (j (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        MvPolynomial.eval (g y).rep b = 0)) →
    ∀ {ι κ : Type*} {P : KahlerCover (fun y => (g y).rep) ι}
      {Q : KahlerCover (fun x => (f x).rep) κ} {A₀ B₀ χ : Form E V 2},
    ModelsCover P (rC ∘ lab) A₀ → ModelsCover Q lab B₀ →
    ∀ {T L : ℝ}, 0 < T → T < L →
    ∀ (hf : Topology.IsClosedEmbedding f),
    (let H := ambientDdc (F := E) Subtype.val f hf (Subtype.val ∘ lab)
     H.mkQ B₀ = H.mkQ A₀ + T • H.mkQ χ) →
    ∀ {μ : Measure V} {φ : ℝ → C^∞⟮II, V; ℝ⟯} {metric : ℝ → SmoothRiemannianMetric II V},
    PositiveSolution L A₀ χ μ φ metric →
    (∀ t ∈ Ioo 0 L, CanonicalKahlerPotential.IsKahler (metric t)) →
    ∀ {U : OverPoint s → ℝ}, Continuous U →
    (∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : S, |φ t (k x) - U x.val| ≤ ε t) →
    ∀ (π : W → OverPoint s), Continuous π →
    ∀ (B : Form E W 2), ModelsCover P π B →
    ∀ (i₀ : N → W) (hi₀ : ContMDiff IC IC ∞ i₀), MeasurableEmbedding (π ∘ i₀) →
    let β := pullback i₀ (SchwarzPotential.contMDiff_real_of_complex hi₀) B
    ∀ (kβ : SmoothRiemannianMetric II N), (∀ x v u, kβ.inner x v u =
        β x ![v, canonicalRealTangentJ x u]) →
    ∀ (θ : Measure (OverPoint s)), (ENNReal.ofReal ((Module.finrank ℂ E).factorial : ℝ) •
      riemannianVolumeMeasure II N kβ).map (π ∘ i₀) = θ →
    ∀ (h : SmoothRiemannianMetric II N) (m₀ : N → ℝ), Continuous m₀ → (∀ x, 0 < m₀ x) →
      HasHigherDensity ((adaptedVolume h m₀).map (π ∘ i₀)) θ →
    ∀ (D : TopologicalSpace.Opens N) [SigmaCompactSpace D] (d : D ≃ₘ⟮IC, IC⟯ S),
    (∀ x : D, π (i₀ x.val) = (d x).val) →
    letI : MeasurableSpace D := borel D
    letI : BorelSpace D := ⟨rfl⟩
    ∀ γ : ℝ → SmoothRiemannianMetric II D, nativeDiscPointTransport (k ∘ d) metric γ →
    ∀ a₀ : ℝ, 0 < a₀ →
      let ν := ENNReal.ofReal a₀ • adaptedVolume (h.restrictOpen D) (fun x : D => m₀ x)
      IsFiniteMeasure ν →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), riemannianVolumeMeasure II D (γ t) ≤ ν) →
      BallData E (OverPoint sR) (fun t x y => (riemannianEDistOf (metric t) (k x) (k y)).toReal)

end MMPCheck.Projective
end
