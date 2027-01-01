/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import RestrictTerminalData
import BallInputDensity
import RicciFlow.Analysis.Elliptic.ResolutionRatio
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross

/-! # Transfer the incoming higher density to another resolution -/

noncomputable section

open Set Filter MeasureTheory Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold

/-- A single power on the target transfers without decreasing its exponent.
The pullback of the reference measure needs only an upper bound. -/
def OpenMoment : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (V : Measure X) [SigmaFinite V]
    (q : X → Y), MeasurableEmbedding q →
  ∀ (W : X → ℝ), Measurable W → (∀ x, 0 ≤ W x) →
  ∀ (θ : Measure Y) (C : ℝ), 0 < C → θ.comap q ≤ ENNReal.ofReal C • V →
  ∀ (f : Y → ℝ) (p : ℝ), Measurable f → (∀ x, 0 ≤ f x) → 1 < p →
    Integrable (fun y => f y ^ p) θ →
    (V.withDensity (fun x => ENNReal.ofReal (W x))).map q ≤
      θ.withDensity (fun y => ENNReal.ofReal (f y)) →
    MemLp W (ENNReal.ofReal p) V

/-- D is cut out on the incoming resolution. Ω belongs to the resolution
carrying the two outgoing classes. Only their common open is identified.
The ceiling and its moment are fixed before the positive time varies. -/
def ResolutionMoment
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (N M : Type) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] : Prop :=
  letI : MeasurableSpace N := borel N
  letI : BorelSpace N := ⟨rfl⟩
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  ∀ {Y : Type*} [MeasurableSpace Y] (ι : N → Y), MeasurableEmbedding ι →
  ∀ (h : SmoothRiemannianMetric 𝓘(ℝ, E) N) (m : N → ℝ),
    Continuous m → (∀ x, 0 < m x) →
  ∀ (θ : Measure Y), HasHigherDensity ((adaptedVolume h m).map ι) θ →
  ∀ (D : TopologicalSpace.Opens N) (Ω : TopologicalSpace.Opens M)
    [SigmaCompactSpace D] [SigmaCompactSpace Ω],
    letI : MeasurableSpace D := borel D
    letI : BorelSpace D := ⟨rfl⟩
    letI : MeasurableSpace Ω := borel Ω
    letI : BorelSpace Ω := ⟨rfl⟩
  ∀ (b : Ω ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ D) (H : SmoothRiemannianMetric 𝓘(ℝ, E) M),
    let q := fun x : Ω => ι (b x).val
    let V := riemannianVolumeMeasure 𝓘(ℝ, E) Ω (H.restrictOpen Ω)
    (∃ C : ℝ, 0 < C ∧ θ.comap q ≤ ENNReal.ofReal C • V) →
    ∃ (W : M → ℝ) (p : ℝ), 1 < p ∧
      MemLp W (ENNReal.ofReal p) (riemannianVolumeMeasure 𝓘(ℝ, E) M H) ∧
      Continuous (fun x : Ω => W x) ∧ (∀ x : Ω, 0 < W x) ∧
      (∀ x ∉ Ω, W x = 0) ∧
      let μ := adaptedVolume (h.restrictOpen D) (fun x : D => m x)
      let ν := V.withDensity (fun x : Ω => ENNReal.ofReal (W x))
      ν = μ.map b.symm ∧
      ∀ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) D) (c : ℝ), 0 < c →
        IsFiniteMeasure (ENNReal.ofReal c • μ) →
        (∀ᶠ t in 𝓝[>] (0 : ℝ),
          riemannianVolumeMeasure 𝓘(ℝ, E) D (g t) ≤ ENNReal.ofReal c • μ) →
        IsFiniteMeasure (ENNReal.ofReal c • ν) ∧
        ∀ᶠ t in 𝓝[>] (0 : ℝ), riemannianVolumeMeasure 𝓘(ℝ, E) Ω
          (Diffeomorph.pullbackMetricCross (g t) b) ≤ ENNReal.ofReal c • ν

end MMPCheck.Projective
end
