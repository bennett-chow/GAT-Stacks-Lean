/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import InitialSegmentInputs
import ResolutionKahler
import CoverGauge
import PositivePoles

/-! # Uniform Sobolev bounds for the actual lifted restart -/

noncomputable section

open Set Filter MeasureTheory Manifold Bundle
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open FCapacityCanonicalApproximation
open DifferentialGeometry.DifferentialForm (pullback)
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
    [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]

attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (Ω : TopologicalSpace.Opens M) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens M) : BorelSpace Ω := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)


local notation "IC" => 𝓘(ℂ, E)

/-- A single finite measure with a superlinear moment dominates all
sufficiently early proper volumes on this open. -/
def RestartDomination (H : SmoothRiemannianMetric II M) (Ω : TopologicalSpace.Opens M)
    [SigmaCompactSpace Ω] (g : ℝ → SmoothRiemannianMetric II Ω) : Prop :=
  ∃ (W : M → ℝ) (p : ℝ), 1 < p ∧ MemLp W (ENNReal.ofReal p) (riemannianVolumeMeasure II M H) ∧
    Continuous (fun x : Ω => W x) ∧ (∀ x : Ω, 0 < W x) ∧
    let ν := (riemannianVolumeMeasure II Ω (H.restrictOpen Ω)).withDensity
      (fun x : Ω => ENNReal.ofReal (W x))
    ∃ c : ℝ, 0 < c ∧ IsFiniteMeasure (ENNReal.ofReal c • ν) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), riemannianVolumeMeasure II Ω (g t) ≤ ENNReal.ofReal c • ν

/-- The actual positive family, a class identity on the regular model,
one pole and the incoming trace and volume data suffice. The metric
transport is fixed before choosing any Sobolev constants. -/
def LiftedRestartSobolev (H : SmoothRiemannianMetric II M) : Prop :=
  CanonicalKahlerPotential.IsKahler H →
  ∀ (Ω : TopologicalSpace.Opens M) [SigmaCompactSpace Ω], Nonempty Ω →
    (∀ᵐ x ∂riemannianVolumeMeasure II M H, x ∈ Ω) →
  ∀ {V : Type} [TopologicalSpace V] [ChartedSpace E V] [IsManifold IC ∞ V] [T2Space V]
    [SigmaCompactSpace V],
    letI : MeasurableSpace V := borel V
    letI : BorelSpace V := ⟨rfl⟩
  ∀ (j : Ω → V), ContMDiff IC IC ∞ j →
  ∀ {X Y Z α ι κ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Fintype α] [DecidableEq α] {n : ℕ}
    (p : X → Z) (f : X → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hf : Topology.IsClosedEmbedding f) {w : Y → α → ℂ}
    {P : KahlerCover w ι} {Q : KahlerCover (fun x => (f x).rep) κ}
    (pM : M → Y) (qM : M → X) (lab₀ : V → Y) (lab : V → X),
    Continuous pM → Continuous qM → Continuous lab₀ → Continuous lab →
    (∀ x z, ProjectiveGerm (fun y => (f y).rep) (qM x) z →
      ContMDiffAt IC 𝓘(ℂ) ∞ (z ∘ qM) x) →
    (∀ x : Ω, lab₀ (j x) = pM x.val) → (∀ x : Ω, lab (j x) = qM x.val) →
  ∀ {A₀ B₀ χ : Form E V 2}, ModelsCover P lab₀ A₀ → ModelsCover Q lab B₀ →
  ∀ (A B : Form E M 2), ModelsCover P pM A → ModelsCover Q qM B →
    (∀ x, SemiposAt A x) → (∀ x, SemiposAt B x) → (∀ x : Ω, PosAt A x.val) →
  ∀ {T L : ℝ}, 0 < T → T < L →
    (let D := ambientDdc (F := E) p f hf (p ∘ lab)
     D.mkQ B₀ = D.mkQ A₀ + T • D.mkQ χ) →
  ∀ (ℓ : C^∞⟮II, Ω; ℝ⟯), (∀ z : ℝ, IsCompact {x | z ≤ ℓ x}) → (∀ x, ℓ x ≤ 0) →
    (∀ x, SemiposAt (manifoldDdc J ℓ ℓ.contMDiff +
      (1 : ℝ) • pullback (Subtype.val : Ω → M) contMDiff_subtype_val B) x) →
  ∀ {μ : Measure V} {φ : ℝ → C^∞⟮II, V; ℝ⟯} {metric : ℝ → SmoothRiemannianMetric II V},
    PositiveSolution L A₀ χ μ φ metric →
    (∀ t ∈ Ioo 0 L, CanonicalKahlerPotential.IsKahler (metric t)) →
  ∀ (U : Y → ℝ), Continuous U →
    (∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : Ω, |φ t (j x) - U (pM x.val)| ≤ ε t) →
  ∀ (g : ℝ → SmoothRiemannianMetric II Ω), nativeDiscPointTransport j metric g →
    RestartDomination H Ω g →
    ∃ S Q : ℝ, 0 < S ∧ 1 < Q ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), OutgoingSobolev (g t) S Q

end MMPCheck.Projective
end
