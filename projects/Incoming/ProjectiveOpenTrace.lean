/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted application on the full inverse image in a projective resolution.
-/
import LiftedCoverTrace
import ResolutionOpenPole
import ResolutionFull
import AmbientAtlasMorphism

/-! # Uniform trace on the actual outgoing labels

The open is the inverse image of the chosen Zariski open in the
outgoing variety. Both the pole and the null set are constructed for
this open, even if it is smaller than the isomorphism locus.
The estimate is stated on the label space, with the marked initial
potential on the contraction target.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {M V N S : Type}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    [TopologicalSpace S] [ChartedSpace E S] [ConnectedSpace S]

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

set_option maxHeartbeats 2100000 in
-- The same two projective maps occur on complex points, in both covers and in the class.
/-- One modulus for all regular labels, with time and potentials in the
given normalization. The endpoint form and pole on M are constructed. -/
theorem projective_open_trace {R X Y : Scheme.{0}} [IsIntegral R]
    [TopologicalSpace.NoetherianSpace X] (p : R ⟶ X) (r : X ⟶ Y)
    (sX : X ⟶ Sℂ) (s : Y ⟶ Sℂ) (hr : r ≫ s = sX)
    {m n : ℕ} (i : X ⟶ Proj (grading m)) (j : Y ⟶ Proj (grading n))
    [IsClosedImmersion i] [IsClosedImmersion j]
    (hi : i ≫ projectiveBase m = sX) (hj : j ≫ projectiveBase n = s)
    (a : M → (Sℂ ⟶ R))
    (hs : nativeDiscPointSections E (fun y => a y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (a y)))
    (h : SmoothRiemannianMetric II M) (hh : CanonicalKahlerPotential.IsKahler h)
    (W : X.Opens) (Ω : TopologicalSpace.Opens M)
    (hΩ : ∀ y, y ∈ Ω ↔ p (a y (IsLocalRing.closedPoint ℂ)) ∈ W)
    (c : Ω ≃ₘ⟮IC, IC⟯ S) (k : S → V)
    (hk : nativeDiscPointForward E k) (hp : nativeDiscPrincipalRange E (range k)) :
    letI := ordinaryTopology sX
    letI := ordinaryTopology s
    let rC := complexPointMap sX s r hr
    ∀ (q : M → OverPoint sX), (∀ y, (q y).val = a y ≫ p) → Continuous q →
    ∀ (lab : V → OverPoint sX), Continuous lab → (∀ x : Ω, lab (k (c x)) = q x.val) →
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
    ∀ (h₀ : SmoothRiemannianMetric II N) (D : TopologicalSpace.Opens N)
      (e : Ω ≃ₘ⟮IC, IC⟯ D) {G : ℝ → N → ℝ} {U₀ : N → ℝ},
    (∀ t ∈ Ioo 0 T, ∀ x, φ t (k (c x)) = G t (e x)) →
    (∀ x : Ω, U (rC (q x.val)) = U₀ (e x)) →
    Tendsto (fun t => eLpNorm (G t - U₀) 1 (riemannianVolumeMeasure II N h₀))
      (𝓝[>] 0) (𝓝 0) →
    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : S, |φ t (k x) - U (rC (lab (k x)))| ≤ ε t := by
  let := ordinaryTopology sX
  let := ordinaryTopology s
  intro rC q hq cq lab cl compat f g hX hY ι κ P Q A₀ B₀ χ ha hb T L hT ht hf hclass
    μ φ metric sol U hU h₀ D e G U₀ he hu trace
  have cr : Continuous rC := ordinary_projective_morphism sX s r hr i j hi hj
  have hcomp (y : M) : (rC (q y)).val = a y ≫ p ≫ r := by
    change (q y).val ≫ r = _
    rw [hq, Category.assoc]
  have : ConnectedSpace Ω := c.symm.surjective.connectedSpace c.symm.continuous
  obtain ⟨hσ, _, hnull⟩ := resolution_full a hs (p ⁻¹ᵁ W) Ω hΩ inferInstance
  obtain ⟨B, hB, _, poles⟩ := resolution_open_pole sX p i hi a hs f hX q hq cq Q
  obtain ⟨ℓ, hkℓ, hn, hpole⟩ := poles W Ω hΩ inferInstance
  obtain ⟨ε, hε, bound⟩ := lifted_cover_trace h hh Ω c k hk hp Subtype.val f hf
    (rC ∘ q) q (rC ∘ lab) lab (cr.comp cq) cq (cr.comp cl) cl
    (fun _ _ hz => ambient_holomorphic s (p ≫ r) j hj g hY a hs (rC ∘ q)
      hcomp (cr.comp cq) hz)
    (fun _ _ hz => ambient_holomorphic sX p i hi f hX a hs q hq cq hz)
    (fun x => congrArg rC (compat x)) compat ha hb hB hT ht hclass ℓ hkℓ hn hpole sol
    (hU.comp (cr.comp cq)) h₀ D e he hu trace (hnull h)
  refine ⟨ε, hε, ?_⟩
  filter_upwards [bound] with t hbound
  intro x
  obtain ⟨z, rfl⟩ := c.surjective x
  change |φ t (k (c z)) - U (rC (lab (k (c z))))| ≤ ε t
  rw [compat]
  exact hbound z

end MMPCheck.Projective
end
