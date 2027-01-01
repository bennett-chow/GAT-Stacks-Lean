/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import ProjectiveDeterminant
import RegularInputs

/-! # Trace and domination for a negative step with a supplied restart

W is the incoming regular manifold, V the outgoing one, and N the
incoming terminal open. Restrict only at the last step to the open
identified with the common labels. The time horizon L and the proper
time T below are outgoing clocks.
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

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
open DifferentialGeometry.DifferentialForm (pullback)

/-- The prescribed outgoing trace and the same normalized incoming
value. No ratio inequality or density on the smaller open is an input. -/
def StepDeterminant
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
    ∀ (lab : V → OverPoint sX) (k : S → V),
    nativeDiscPointForward E k → nativeDiscPrincipalRange E (range k) →
    (∀ x, rC (lab (k x)) = x.val) →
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
    ∀ {μ : Measure V} {φ : ℝ → C^∞⟮𝓘(ℝ, E), V; ℝ⟯} {metric : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V},
    PositiveSolution L A₀ χ μ φ metric →
    ∀ {U : OverPoint s → ℝ}, Continuous U →
    ∀ (h₀ : SmoothRiemannianMetric 𝓘(ℝ, E) (OverPoint sN)) {G : ℝ → OverPoint sN → ℝ},
    (∀ t ∈ Ioo 0 T, ∀ (x : S) (z : OverPoint sN), q' z = lab (k x) → φ t (k x) = G t z) →
    Tendsto (fun t => eLpNorm (G t - U ∘ rC ∘ q') 1
      (riemannianVolumeMeasure 𝓘(ℝ, E) (OverPoint sN) h₀)) (𝓝[>] 0) (𝓝 0) →
    ∀ (B : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E),
    DensitySlope μ B χ → (∀ t ∈ Ioo 0 L, CanonicalKahlerPotential.IsKahler (metric t)) →
    ∀ (z : W → OverPoint (ρ ≫ s)) (ν : Measure W) {κ₀ κ₁ : Type*}
      (M : PresentedVolume iZ z B ν κ₀ (fun _ => rfl))
      (_ : PresentedVolume i lab B μ κ₁ (fun _ => rfl)),
    RelativelyAmpleNegative ρ (fun y => M.D y) →
    let π := complexPointMap (ρ ≫ s) s ρ rfl ∘ z
    ∀ (Bminus : Form E W 2), ModelsCover P π Bminus →
    ∀ (i₀ : N → W) (hi₀ : nativeDiscPointForward E i₀) (B₁ : Form E N 2),
    pullback i₀ (SchwarzPotential.contMDiff_real_of_complex hi₀.1) Bminus = B₁ →
    ∀ (h₁ k₀ : SmoothRiemannianMetric 𝓘(ℝ, E) N) (m₀ : N → ℝ) (σ : Form E N 2) {a₀ c C : ℝ},
    TerminalData h₁ k₀ m₀ (U ∘ π ∘ i₀) B₁ σ a₀ c C →
    adaptedVolume h₁ m₀ = ν.comap i₀ →
    ∀ (D : TopologicalSpace.Opens N) [SigmaCompactSpace D]
      (d : D ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ S), (∀ x : D, π (i₀ x.val) = (d x).val) →
    ∀ b₀ : ℝ, 0 < b₀ → b₀ < T →
    (∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : S, |φ t (k x) - U x.val| ≤ ε t) ∧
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
