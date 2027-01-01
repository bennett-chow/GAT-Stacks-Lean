/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import ProjectiveDeterminant
import FrameInputs

/-! # Restart on the originally marked regular manifolds

The comparison uses the norm of each canonical multiple in its given
frames. Select one pair of lifts before taking any proper time window.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff _root_.Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra

local notation "pt" => IsLocalRing.closedPoint ℂ
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
open DifferentialGeometry.DifferentialForm (pullback)

/-- Read the outgoing equation with its frame curvature, and the incoming
terminal data on the original open. Only surjectivity on the target open
is required from the incoming parametrization. -/
def MarkedRestart
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (W V N : Type) [TopologicalSpace W] [ChartedSpace E W] [IsManifold 𝓘(ℂ, E) ∞ W]
    [T2Space W] [SigmaCompactSpace W]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N] : Prop :=
  letI : MeasurableSpace W := borel W
  letI : BorelSpace W := ⟨rfl⟩
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  letI : MeasurableSpace N := borel N
  letI : BorelSpace N := ⟨rfl⟩
  ∀ {R R' X Y Z : Scheme.{0}}
    [IsIntegral R] [IsIntegral R'] [IsIntegral Y] [IsIntegral X] [IsIntegral Z]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]
    [CompactSpace X] [CompactSpace Z]
    (ρ : Z ⟶ Y) [IsProper ρ]
    (p : R ⟶ X) (p' : R' ⟶ X) (r : X ⟶ Y)
    (sR : R ⟶ Sℂ) (sN : R' ⟶ Sℂ) (sX : X ⟶ Sℂ) (s : Y ⟶ Sℂ)
    [IsProper sX] [IsProper (ρ ≫ s)]
    (_ : p ≫ sX = sR) (hp' : p' ≫ sX = sN) (hr : r ≫ s = sX)
    {a b m n : ℕ} (iR : R ⟶ Proj (grading a)) (iN : R' ⟶ Proj (grading b))
    (i : X ⟶ Proj (grading m)) (j : Y ⟶ Proj (grading n))
    [IsClosedImmersion iR] [IsClosedImmersion iN] [IsClosedImmersion i] [IsClosedImmersion j]
    (_ : iR ≫ projectiveBase a = sR) (hiN : iN ≫ projectiveBase b = sN)
    (_ : i ≫ projectiveBase m = sX) (_ : j ≫ projectiveBase n = s)
    {l : ℕ} (iZ : Z ⟶ Proj (grading l)) [IsClosedImmersion iZ]
    (_ : iZ ≫ projectiveBase l = ρ ≫ s)
    (_ : ∀ x : X, Order.coheight x = 1 → Order.coheight (r x) = 1)
    (_ : ∀ y : Y, Order.coheight y = 1 → IsIntegrallyClosed (Y.presheaf.stalk y))
    (_ : ∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z))
    (_ : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (O : Y.Opens) [IsIso (ρ ∣_ O)] [Nonempty O] [IsIso (r ∣_ O)]
    [IsIso ((p ≫ r) ∣_ O)] [IsIso ((p' ≫ r) ∣_ O)],
    letI := ordinaryTopology sR
    letI := ordinaryTopology sN
    letI := ordinaryTopology (ρ ≫ s)
    letI : Algebra ℂ Z.functionField := modelScalars (ρ ≫ s)
    letI : Algebra ℂ X.functionField := modelScalars sX
    letI := ordinaryTopology sX
    letI := ordinaryTopology s
    letI : MeasurableSpace (OverPoint sN) := borel _
    letI : BorelSpace (OverPoint sN) := ⟨rfl⟩
    letI : T2Space (OverPoint sN) := ordinary_projective_hausdorff sN iN hiN
    letI : CompactSpace (OverPoint sN) := (ordinary_compact_embedding sN b iN hiN).1
    let q' := complexPointMap sN sX p' hp'
    let rC := complexPointMap sX s r hr
    let S := {y : OverPoint s | y.val (IsLocalRing.closedPoint ℂ) ∈ O}
    ∀ [ChartedSpace E (OverPoint sR)] [IsManifold 𝓘(ℂ, E) ∞ (OverPoint sR)]
      [ChartedSpace E (OverPoint sN)] [IsManifold 𝓘(ℂ, E) ∞ (OverPoint sN)]
      [ChartedSpace E S] [IsManifold 𝓘(ℂ, E) ∞ S] [ConnectedSpace S],
    nativeDiscPointCompatible a iR E (fun z : OverPoint sR => z.val) →
    nativeDiscPointCompatible b iN E (fun z : OverPoint sN => z.val) →
    nativeDiscPointCompatible n j E (fun x : S => x.val.val) →
    ∀ h : SmoothRiemannianMetric 𝓘(ℝ, E) (OverPoint sR), CanonicalKahlerPotential.IsKahler h →
    (∀ y : OverPoint s, y.val pt ∈ O → IsRegularLocalRing (Y.presheaf.stalk (y.val pt))) →
    Order.krullDim X = ↑(Module.finrank ℂ E) → Order.krullDim Z = ↑(Module.finrank ℂ E) →
    ∀ lab : V → OverPoint sX, Topology.IsEmbedding lab →
    range lab = {x | IsRegularLocalRing (X.presheaf.stalk (x.val pt))} →
    ∀ (f : OverPoint sX → Projectivization ℂ (Fin (m + 1) → ℂ)),
    ∀ (g : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ)),
    (∀ (y : OverPoint sX) (b : MvPolynomial (Fin (m + 1)) ℂ), b.IsHomogeneous 1 →
      (b ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        MvPolynomial.eval (f y).rep b = 0)) →
    (∀ (y : OverPoint s) (b : MvPolynomial (Fin (n + 1)) ℂ), b.IsHomogeneous 1 →
      (b ∈ (j (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        MvPolynomial.eval (g y).rep b = 0)) →
    AnalyticGerms E (fun x => (f x).rep) lab →
    ∀ {ι κ : Type*} {P : KahlerCover (fun y => (g y).rep) ι}
      {Q : KahlerCover (fun x => (f x).rep) κ} {A₀ B₀ χ : Form E V 2},
    ModelsCover P (rC ∘ lab) A₀ → ModelsCover Q lab B₀ →
    ∀ {T L : ℝ}, 0 < T → T < L →
    ∀ (hf : Topology.IsClosedEmbedding f),
    (let H := ambientDdc (F := E) Subtype.val f hf (Subtype.val ∘ lab)
     H.mkQ B₀ = H.mkQ A₀ + T • H.mkQ χ) →
    ∀ {μ : Measure V} {φ : ℝ → C^∞⟮𝓘(ℝ, E), V; ℝ⟯} {metric : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V},
    PositiveSolution L A₀ χ μ φ metric →
    ∀ {U : OverPoint s → ℝ}, Continuous U →
    ∀ (h₀ : SmoothRiemannianMetric 𝓘(ℝ, E) (OverPoint sN)) {G : ℝ → OverPoint sN → ℝ},
    (∀ t ∈ Ioo 0 T, ∀ v : V, rC (lab v) ∈ S →
      ∀ z : OverPoint sN, q' z = lab v → φ t v = G t z) →
    Tendsto (fun t => eLpNorm (G t - U ∘ rC ∘ q') 1
      (riemannianVolumeMeasure 𝓘(ℝ, E) (OverPoint sN) h₀)) (𝓝[>] 0) (𝓝 0) →
    ∀ (B : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E),
    (∀ t ∈ Ioo 0 L, CanonicalKahlerPotential.IsKahler (metric t)) →
    ∀ (z : W → OverPoint (ρ ≫ s)) (ν : Measure W), Topology.IsEmbedding z →
    (∀ v, IsRegularLocalRing (Z.presheaf.stalk ((z v).val pt))) →
    ∀ fZ : OverPoint (ρ ≫ s) → Projectivization ℂ (Fin (l + 1) → ℂ),
    Topology.IsClosedEmbedding fZ →
    (∀ (y : OverPoint (ρ ≫ s)) (b : MvPolynomial (Fin (l + 1)) ℂ), b.IsHomogeneous 1 →
      (b ∈ (iZ (y.val pt)).asHomogeneousIdeal ↔ MvPolynomial.eval (fZ y).rep b = 0)) →
    AnalyticGerms E (fun y => (fZ y).rep) z →
    ∀ {κ₀ κ₁ : Type*} (M : OriginalFrames fZ E κ₀ (fun _ => rfl))
      (A : OriginalFrames f E κ₁ (fun _ => rfl)),
    let HM := metricWeights (ρ ≫ s) (fun x => (M.ℓ : ℤ) * M.D x) M.d M.norm
    let HA := metricWeights sX (fun x => (A.ℓ : ℤ) * A.D x) A.d A.norm
    HermitianVolume (fun w => (z w).val) M.B B M.ℓ M.U M.d HM M.C ν →
    HermitianVolume (fun v => (lab v).val) A.B B A.ℓ A.U A.d HA A.C μ →
    FrameSlope (fun v => (lab v).val) A.U HA A.ℓ χ →
    RelativelyAmpleNegative ρ (fun y => M.D y) →
    let π := complexPointMap (ρ ≫ s) s ρ rfl ∘ z
    ∀ (Bminus : Form E W 2), ModelsCover P π Bminus →
    ∀ (i₀ : N → W) (hi₀ : nativeDiscPointForward E i₀) (B₁ : Form E N 2),
    pullback i₀ (SchwarzPotential.contMDiff_real_of_complex hi₀.1) Bminus = B₁ →
    ∀ (h₁ k₀ : SmoothRiemannianMetric 𝓘(ℝ, E) N) (m₀ : N → ℝ) (σ : Form E N 2) {a₀ c C : ℝ},
    TerminalData h₁ k₀ m₀ (U ∘ π ∘ i₀) B₁ σ a₀ c C →
    adaptedVolume h₁ m₀ = ν.comap i₀ →
    (∀ y : OverPoint s, y.val pt ∈ O → ∃ x, π (i₀ x) = y) →
    ∃ (k : S → V) (D : TopologicalSpace.Opens N) (d : D ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ S),
    nativeDiscPointForward E k ∧ nativeDiscPrincipalRange E (range k) ∧
    (∀ x, rC (lab (k x)) = x.val) ∧
    (∀ x : S, ∀ v, rC (lab v) = x.val → v = k x) ∧
    (∀ y, y ∈ D ↔ π (i₀ y) ∈ S) ∧
    (∀ x : D, π (i₀ x.val) = (d x).val) ∧
    ∀ b₀ : ℝ, 0 < b₀ → b₀ < T →
    (∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : S, |φ t (k x) - U x.val| ≤ ε t) ∧
    letI : SigmaCompactSpace D := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) D.isOpen)
    letI : MeasurableSpace D := borel D
    letI : BorelSpace D := ⟨rfl⟩
    ∃ gplus : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) D, nativeDiscPointTransport (k ∘ d) metric gplus ∧
      ∃ K : ℝ, let ν := ENNReal.ofReal (Real.exp K / ((Module.finrank ℂ E).factorial : ℝ)) •
          adaptedVolume (h₁.restrictOpen D) (fun x : D => m₀ x)
        IsFiniteMeasure ν ∧ IsFiniteMeasure (ν.map (k ∘ d)) ∧
        ∀ t ∈ Ioo 0 b₀, riemannianVolumeMeasure 𝓘(ℝ, E) D (gplus t) ≤ ν ∧
          riemannianVolumeMeasure 𝓘(ℝ, E) V (metric t) ≤ ν.map (k ∘ d)

end MMPCheck.Projective
end
