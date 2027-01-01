/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.OriginalRadiusLipschitz
import CheegerColdingNaber.Geometry.Metric.IntrinsicSharpCompactness

/-! Constructing sharp compact limits directly from original harmonic data. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Original harmonic squared-gradient errors on the radius-8rho ball
construct a globally 1-Lipschitz ambient limit of the centered functions on
closed radius-rho balls. No source gradient, Lipschitz constant, limit function
or uniform function convergence is supplied as an input. -/
theorem exists_original_sharp_harmonic_realization_limit
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {ρ : ℝ} (hρ : 0 < ρ)
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i) (hδzero : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (8 * ρ))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ i) / (4 * ρ) ^ 2))
    (u : ∀ i, M i → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i)
      (riemannianBallOf (g i) (o i) (8 * ρ)))
    (hharm : ∀ i x, x ∈ riemannianBallOf (g i) (o i) (8 * ρ) →
      laplacian (LeviCivita (g i)) (g i) (u i) x = 0)
    {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) ρ → Z)
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    (S : TopologicalSpace.NonemptyCompacts Z)
    (hHaus : Tendsto (fun i => Metric.hausdorffDist (Set.range (e i)) (S : Set Z))
      atTop (𝓝 0)) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    (∀ i, IntegrableOn (fun x => (normGradSqFun (g i) (u i) x - 1) ^ 2)
      (riemannianBallOf (g i) (o i) (8 * ρ)) (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i, (∫ x in riemannianBallOf (g i) (o i) (8 * ρ),
      (normGradSqFun (g i) (u i) x - 1) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (δ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) (8 * ρ))) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : Z → ℝ, LipschitzWith 1 F ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∀ x : riemannianClosedBallOf (g (φ i)) (o (φ i)) ρ,
          |u (φ i) x - u (φ i) (o (φ i)) - F (e (φ i) x)| < ε := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  intro hGi hG
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hscale : 2 * (4 * ρ) = 8 * ρ := by ring
  have hquarter : (4 * ρ) / 4 = ρ := by ring
  obtain ⟨C, hC, hLip⟩ := exists_original_radius_lipschitz_constants M g hg o hn
    (fun _ => 4 * ρ) (fun _ => by positivity) δ hδ hδzero
    (by simpa only [hscale] using hRic) u
    (by simpa only [hscale] using hu) (by simpa only [hscale] using hharm)
    (by simpa only [hscale] using hGi) (by simpa only [hscale] using hG)
  apply exists_intrinsic_sharp_realization_limit M g hg o hρ e he S hHaus u hC
  simpa only [hquarter] using hLip
end DifferentialGeometry
