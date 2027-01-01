/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import DominatedUpperInputs
import RestrictTerminalData
import RestartForm
import PrecomposeLift
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness

/-! # Comparison on the incoming labels from the marked restart -/

noncomputable section
open Set Filter Manifold Bundle MeasureTheory Metric ComplexManifold
open ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.DifferentialForm (pullback)
open scoped Topology ContDiff Manifold

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
/-- Compare distances using the incoming terminal metric on the original
regular open O. The smaller resolution open D carries only the estimates.
The horizontal bound concerns the given outgoing form on the labels. -/
def LabelUpper (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (W V N S : Type)
    [TopologicalSpace W] [ChartedSpace E W] [IsManifold 𝓘(ℂ, E) ∞ W] [T2Space W]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℂ, E) ∞ S] [ConnectedSpace S] : Prop :=
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  letI : MeasurableSpace N := borel N
  letI : BorelSpace N := ⟨rfl⟩
  ∀ {Y α ι : Type*} [TopologicalSpace Y] [Fintype α] [DecidableEq α]
    {w : Y → α → ℂ} {P : KahlerCover w ι}
    {p₀ : W → Y} {q : V → Y} (_ : Continuous p₀) (_ : Continuous q)
    {B : Form E W 2} {A χ : Form E V 2}, ModelsCover P p₀ B → ModelsCover P q A →
  ∀ (i : N → W) (hi : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ i) {β : Form E N 2},
    pullback i (SchwarzPotential.contMDiff_real_of_complex hi) B = β →
  ∀ (h kT kβ : SmoothRiemannianMetric 𝓘(ℝ, E) N) (m : N → ℝ) (U : Y → ℝ)
    {σ : Form E N 2} {a c C : ℝ}, TerminalData h kT m (U ∘ p₀ ∘ i) β σ a c C →
    (∀ x v w, kβ.inner x v w = β x ![v, canonicalRealTangentJ x w]) →
  ∀ (l : S → Y) (k : S → V), nativeDiscPointForward E k → nativeDiscPrincipalRange E (range k) →
    (∀ x, q (k x) = l x) →
  ∀ (D : TopologicalSpace.Opens N) [SigmaCompactSpace D] (d : D ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ S),
    (∀ x : D, p₀ (i x.val) = l (d x)) →
    letI : MeasurableSpace D := borel D
    letI : BorelSpace D := ⟨rfl⟩
  ∀ {T : ℝ} (_ : 0 < T) {μ : Measure V} {φ : ℝ → C^∞⟮𝓘(ℝ, E), V; ℝ⟯}
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V}, PositiveSolution T A χ μ φ g →
    (∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : S, |φ t (k x) - U (l x)| ≤ ε t) →
  ∀ (r : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) D), nativeDiscPointTransport (k ∘ d) g r →
    (∃ R : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      riemannianVolumeMeasure 𝓘(ℝ, E) D (r t) ≤ ENNReal.ofReal (Real.exp R /
        ((Module.finrank ℂ E).factorial : ℝ)) •
        adaptedVolume (h.restrictOpen D) (fun x : D => m x)) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : S, ∀ v : TangentSpace 𝓘(ℝ, E) (k x),
      δ * A (k x) ![v, canonicalRealTangentJ (k x) v] ≤ (g t).inner (k x) v v) →
  ∀ {O : Type} [TopologicalSpace O] [ChartedSpace E O]
    [IsManifold 𝓘(ℂ, E) ∞ O] [T2Space O]
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) O) (j : N → O),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j → nativeDiscPointIsometry kT g₀ j →
  ∀ (D₁ : TopologicalSpace.Opens O) (b : D₁ ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ S),
    (∀ x : D, j x.val = (b.symm (d x)).val) →
    let a₀ : S ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ D₁ :=
      ⟨b.symm.toEquiv, SchwarzPotential.contMDiff_real_of_complex b.symm.contMDiff,
        SchwarzPotential.contMDiff_real_of_complex b.contMDiff⟩
    letI : T2Space S := d.toHomeomorph.t2Space
    let gS := Diffeomorph.pullbackMetricCross (g₀.restrictOpen D₁) a₀
    PairUpper (fun t x y => (riemannianEDistOf (g t) (k x) (k y)).toReal)
      (fun x y => (riemannianEDistOf gS x y).toReal)

end MMPCheck.Projective
end
