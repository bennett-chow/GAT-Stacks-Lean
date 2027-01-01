/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted volume comparison for the prescribed restart.
-/
import ProjectiveLabelPoles
import LabelDeterminant
import RestartForm

/-! # The trace and volume estimates with a common target cover

The incoming regular model and outgoing regular model see one target
potential and one cover. Two different resolutions of the outgoing
model are allowed. No map between compact resolutions is needed.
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {V : Type} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V]

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

open DifferentialGeometry.DifferentialForm (pullback)
variable {N W : Type} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [TopologicalSpace W] [ChartedSpace E W] [IsManifold 𝓘(ℂ, E) ∞ W] [T2Space W]
private local instance (D : TopologicalSpace.Opens N) : MeasurableSpace D := borel D
private local instance (D : TopologicalSpace.Opens N) : BorelSpace D := ⟨rfl⟩

set_option maxHeartbeats 3500000 in
-- Compare the two projective resolutions, both model labels and the restricted incoming forms.
/-- The normalized resolution trace yields both the uniform estimate on all
regular labels and a finite dominating measure. The log ratio hypothesis
refers to the adapted measure of the prescribed outgoing scalar equation. -/
theorem projective_determinant {R R' X Y : Scheme.{0}}
    [IsIntegral R] [IsIntegral R'] [IsIntegral Y]
    (p : R ⟶ X) (p' : R' ⟶ X) (r : X ⟶ Y)
    (sR : R ⟶ Sℂ) (sN : R' ⟶ Sℂ) (sX : X ⟶ Sℂ) (s : Y ⟶ Sℂ)
    (hp : p ≫ sX = sR) (hp' : p' ≫ sX = sN) (hr : r ≫ s = sX)
    {a b m n : ℕ} (iR : R ⟶ Proj (grading a)) (iN : R' ⟶ Proj (grading b))
    (i : X ⟶ Proj (grading m)) (j : Y ⟶ Proj (grading n))
    [IsClosedImmersion iR] [IsClosedImmersion iN] [IsClosedImmersion i] [IsClosedImmersion j]
    (hiR : iR ≫ projectiveBase a = sR) (hiN : iN ≫ projectiveBase b = sN)
    (hi : i ≫ projectiveBase m = sX) (hj : j ≫ projectiveBase n = s)
    (O : Y.Opens) [Nonempty O] [IsIso (r ∣_ O)] [IsIso ((p ≫ r) ∣_ O)] [IsIso ((p' ≫ r) ∣_ O)] :
    letI := ordinaryTopology sR
    letI := ordinaryTopology sN
    letI := ordinaryTopology sX
    letI := ordinaryTopology s
    letI : MeasurableSpace (OverPoint sN) := borel _
    letI : BorelSpace (OverPoint sN) := ⟨rfl⟩
    letI : T2Space (OverPoint sN) := ordinary_projective_hausdorff sN iN hiN
    letI : CompactSpace (OverPoint sN) := (ordinary_compact_embedding sN b iN hiN).1
    let q' := complexPointMap sN sX p' hp'
    let rC := complexPointMap sX s r hr
    let S := {y : OverPoint s | y.val (IsLocalRing.closedPoint ℂ) ∈ O}
    ∀ [ChartedSpace E (OverPoint sR)] [IsManifold IC ∞ (OverPoint sR)]
      [ChartedSpace E (OverPoint sN)] [IsManifold IC ∞ (OverPoint sN)]
      [ChartedSpace E S] [IsManifold IC ∞ S] [ConnectedSpace S],
    nativeDiscPointCompatible a iR E (fun z : OverPoint sR => z.val) →
    nativeDiscPointCompatible b iN E (fun z : OverPoint sN => z.val) →
    nativeDiscPointCompatible n j E (fun x : S => x.val.val) →
    ∀ h : SmoothRiemannianMetric II (OverPoint sR), CanonicalKahlerPotential.IsKahler h →
    ∀ (lab : V → OverPoint sX), Continuous lab → ∀ k : S → V,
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
    ∀ {μ : Measure V} {φ : ℝ → C^∞⟮II, V; ℝ⟯} {metric : ℝ → SmoothRiemannianMetric II V},
    PositiveSolution L A₀ χ μ φ metric →
    ∀ {U : OverPoint s → ℝ}, Continuous U →
    ∀ (h₀ : SmoothRiemannianMetric II (OverPoint sN)) {G : ℝ → OverPoint sN → ℝ},
    (∀ t ∈ Ioo 0 T, ∀ (x : S) (z : OverPoint sN), q' z = lab (k x) → φ t (k x) = G t z) →
    Tendsto (fun t => eLpNorm (G t - U ∘ rC ∘ q') 1
      (riemannianVolumeMeasure II (OverPoint sN) h₀)) (𝓝[>] 0) (𝓝 0) →
    ∀ (B : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E),
    DensitySlope μ B χ → (∀ t ∈ Ioo 0 L, CanonicalKahlerPotential.IsKahler (metric t)) →
    ∀ (π : W → OverPoint s), Continuous π → ∀ (Bminus : Form E W 2), ModelsCover P π Bminus →
    ∀ (i₀ : N → W) (hi₀ : ContMDiff IC IC ∞ i₀) (B₁ : Form E N 2),
    pullback i₀ (SchwarzPotential.contMDiff_real_of_complex hi₀) Bminus = B₁ →
    ∀ (D : TopologicalSpace.Opens N) [T2Space D] [SigmaCompactSpace D]
      (d : D ≃ₘ⟮IC, IC⟯ S) (q : N → OverPoint s),
    (∀ x : D, π (i₀ x.val) = q x.val) → (∀ x : D, q x.val = (d x).val) →
    ∀ (h₁ k₀ : SmoothRiemannianMetric II D) (m₀ : D → ℝ)
      (σ : Form E D 2) {a₀ c C : ℝ},
    TerminalData h₁ k₀ m₀ (fun x : D => U (q x.val))
      (pullback (Subtype.val : D → N) contMDiff_subtype_val B₁) σ a₀ c C →
    (∀ p₀ : D → ℝ, Continuous p₀ → (∀ x, 0 < p₀ x) →
      μ.comap (k ∘ d) = adaptedVolume h₁ p₀ → ∃ K : ℝ, ∀ x, K ≤ Real.log (m₀ x / p₀ x)) →
    ∀ b₀ : ℝ, 0 < b₀ → b₀ < T →
    (∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : S, |φ t (k x) - U x.val| ≤ ε t) ∧
    ∃ gplus : ℝ → SmoothRiemannianMetric II D, nativeDiscPointTransport (k ∘ d) metric gplus ∧
      ∃ K : ℝ, let ν := ENNReal.ofReal (Real.exp K / ((Module.finrank ℂ E).factorial : ℝ)) •
          adaptedVolume h₁ m₀
        IsFiniteMeasure ν ∧ IsFiniteMeasure (ν.map (k ∘ d)) ∧
        ∀ t ∈ Ioo 0 b₀, riemannianVolumeMeasure II D (gplus t) ≤ ν ∧
          riemannianVolumeMeasure II V (metric t) ≤ ν.map (k ∘ d) := by
  let := ordinaryTopology sR
  let := ordinaryTopology sN
  let := ordinaryTopology sX
  let := ordinaryTopology s
  let : MeasurableSpace (OverPoint sN) := borel _
  let : BorelSpace (OverPoint sN) := ⟨rfl⟩
  let : T2Space (OverPoint sN) := ordinary_projective_hausdorff sN iN hiN
  let : CompactSpace (OverPoint sN) := (ordinary_compact_embedding sN b iN hiN).1
  intro q' rC S _ _ _ _ _ _ _ hR hN hS h hh lab cl k hk hpr mark
    f g hX hY ι κ P Q A₀ B₀ χ ha hb T L hT ht hf hclass μ φ metric sol U hU h₀ G he trace
    B hs hg π cp Bminus hB i₀ hi₀ B₁ res D _ _ d q hm hq h₁ k₀ m₀ σ a₀ c C hin low b₀ hpos hlt
  have tr := two_resolution_trace p p' r sR sN sX s hp hp' hr iR iN i j hiR hiN hi hj O
    hR hN hS h hh lab cl k hk hpr mark f g hX hY ha hb hT ht hf hclass sol hU h₀ he trace
  have poles := projective_label_poles p r sR sX s hp hr iR i j hiR hi hj O
    hR hS lab cl k mark f g hX hY ha hb hT hf hclass hk.1
  have cr := ordinary_projective_morphism sX s r hr i j hi hj
  have compat (x : D) : (rC ∘ lab) ((k ∘ d) x) = π (i₀ x.val) :=
    (mark (d x)).trans ((hm x).trans (hq x)).symm
  have eA := restart_form cp (cr.comp cl) hB ha i₀ hi₀ res D
    (k ∘ d) (hk.1.comp d.contMDiff) compat
  exact ⟨tr, label_determinant d k hk hpr h₁ k₀ m₀ _
    (fun x : S => U x.val) (fun x => congrArg U (hq x)) _ σ hin B hpos hlt ht
    hs sol hg low tr poles eA⟩

end MMPCheck.Projective
end
