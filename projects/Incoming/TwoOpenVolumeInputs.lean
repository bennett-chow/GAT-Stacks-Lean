/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import AmbientCeilingInputs
import LiftedRestartInputs

/-! # Transport the actual restart domination between two different opens -/

noncomputable section

open Set Filter MeasureTheory Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold

open ComplexManifold.PotentialCurrent DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow FCapacityCanonicalApproximation
open DifferentialGeometry.DifferentialForm (pullback)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

/-- Use the higher density from the incoming theorem and the finite
volume bound from the restart. Both lifted metrics are fixed in advance
as transports of the identical regular metric. -/
def TwoOpenVolume (N M : Type) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [CompactSpace M] : Prop :=
  letI : MeasurableSpace N := borel N
  letI : BorelSpace N := ⟨rfl⟩
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  ∀ {Y I J : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [Fintype I] [DecidableEq I]
    {w : Y → I → ℂ} (P : KahlerCover w J)
    {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold IC ∞ V] [T2Space V]
    (p : V → Y) (r : M → Y), Continuous p → Continuous r →
  ∀ (B : Form E V 2) (A : Form E M 2), ModelsCover P p B → ModelsCover P r A →
  ∀ (i : N → V) (hi : ContMDiff IC IC ∞ i) (ι : N → Y), MeasurableEmbedding ι →
    (∀ y, p (i y) = ι y) →
    let β := pullback i (SchwarzPotential.contMDiff_real_of_complex hi) B
    ∀ (k : SmoothRiemannianMetric II N), (∀ x v u, k.inner x v u =
        β x ![v, canonicalRealTangentJ x u]) →
    ∀ (θ : Measure Y), (ENNReal.ofReal ((Module.finrank ℂ E).factorial : ℝ) •
      riemannianVolumeMeasure II N k).map ι = θ →
    ∀ (h : SmoothRiemannianMetric II N) (m : N → ℝ), Continuous m → (∀ y, 0 < m y) →
      HasHigherDensity ((adaptedVolume h m).map ι) θ →
    ∀ (D : TopologicalSpace.Opens N) (Ω : TopologicalSpace.Opens M)
      [SigmaCompactSpace D] [SigmaCompactSpace Ω],
      letI : MeasurableSpace D := borel D
      letI : BorelSpace D := ⟨rfl⟩
      letI : MeasurableSpace Ω := borel Ω
      letI : BorelSpace Ω := ⟨rfl⟩
    ∀ (b : Ω ≃ₘ⟮II, II⟯ D), ContMDiff IC IC ∞ b →
      (∀ x : Ω, ι (b x).val = r x.val) →
    ∀ (H : SmoothRiemannianMetric II M), CanonicalKahlerPotential.IsKahler H →
      (∀ x : Ω, PosAt A x.val) ∧
      ∀ {O : Type} [TopologicalSpace O] [ChartedSpace E O] [IsManifold IC ∞ O]
        (j : D → O) (j' : Ω → O), ContMDiff II II ∞ j → (∀ x, j (b x) = j' x) →
      ∀ (metric : ℝ → SmoothRiemannianMetric II O) (γ : ℝ → SmoothRiemannianMetric II D)
        (g : ℝ → SmoothRiemannianMetric II Ω), nativeDiscPointTransport j metric γ →
        nativeDiscPointTransport j' metric g →
      ∀ a : ℝ, 0 < a →
        let μ := ENNReal.ofReal a • adaptedVolume (h.restrictOpen D) (fun x : D => m x)
        IsFiniteMeasure μ → (∀ᶠ t in 𝓝[>] (0 : ℝ), riemannianVolumeMeasure II D (γ t) ≤ μ) →
        RestartDomination H Ω g

end MMPCheck.Projective
end
