/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.OriginalSharpHarmonicFamily
import CheegerColdingNaber.Geometry.RicciLimit.HarmonicGramLimitDirections
import CheegerColdingNaber.Topology.MetricSpace.EuclideanDirectionalLipschitz

/-! Constructed harmonic limits with optimal unit Lipschitz constant. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Original harmonic Gram data construct all coordinate limits on one
common subsequence. Every unit scalar combination has optimal restriction
Lipschitz constant one. Neither a limit function nor convergence is assumed. -/
theorem exists_optimal_harmonic_gram_realization_limit
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 8)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i) / 16))
    {k : ℕ} (u : ∀ i, Fin k → M i → ℝ)
    (hu : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i j) (riemannianBallOf (g i) (o i) 8))
    (hharm : ∀ i j x, x ∈ riemannianBallOf (g i) (o i) 8 →
      laplacian (LeviCivita (g i)) (g i) (u i j) x = 0)
    {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) 1 → Z)
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    (S : TopologicalSpace.NonemptyCompacts Z)
    (hHaus : Tendsto (fun i => Metric.hausdorffDist (range (e i)) (S : Set Z))
      atTop (𝓝 0)) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    (∀ i j l, IntegrableOn (fun x =>
      ((g i).inner x (gradFun (g i) (u i j) x) (gradFun (g i) (u i l) x) -
        if j = l then 1 else 0) ^ 2) (riemannianBallOf (g i) (o i) 8)
      (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i j l, (∫ x in riemannianBallOf (g i) (o i) 8,
      ((g i).inner x (gradFun (g i) (u i j) x) (gradFun (g i) (u i l) x) -
        if j = l then 1 else 0) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (κ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 8)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : Fin k → Z → ℝ,
      (∀ j, LipschitzWith 1 (F j)) ∧
      LipschitzOnWith 1 (fun x => WithLp.toLp 2 (fun j => F j x)) (S : Set Z) ∧
      (∀ c : Fin k → ℝ, (∑ j, c j ^ 2) = 1 →
        LipschitzOnWith 1 (fun x => ∑ j, c j * F j x) (S : Set Z) ∧
        ∀ K : ℝ≥0, LipschitzOnWith K (fun x => ∑ j, c j * F j x) (S : Set Z) →
          1 ≤ (K : ℝ)) ∧
      ∀ j, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∀ x : riemannianClosedBallOf (g (φ i)) (o (φ i)) 1,
          |u (φ i) j x - u (φ i) j (o (φ i)) - F j (e (φ i) x)| < ε := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hGi hG
  have hscalarI (i : ℕ) (j : Fin k) :
      IntegrableOn (fun x => (normGradSqFun (g i) (u i j) x - 1) ^ 2)
        (riemannianBallOf (g i) (o i) 8) (riemannianVolumeMeasure I (M i) (g i)) := by
    simpa only [normGradSqFun_def, ite_true] using hGi i j j
  have hscalar (i : ℕ) (j : Fin k) :
      (∫ x in riemannianBallOf (g i) (o i) 8,
        (normGradSqFun (g i) (u i j) x - 1) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (κ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 8) := by
    simpa only [normGradSqFun_def, ite_true] using hG i j j
  obtain ⟨φ, hφ, F, hF, happ⟩ := exists_original_sharp_harmonic_family_limit
    M g hg o hn (by norm_num : (0 : ℝ) < 1) κ hκ hκzero
    (by norm_num at hRic ⊢; exact hRic) u
    (by simpa only [mul_one] using hu) (by simpa only [mul_one] using hharm)
    e he S hHaus (by simpa only [mul_one] using hscalarI)
    (by simpa only [mul_one] using hscalar)
  have hdir := optimal_restriction_of_harmonic_gram_limit
    (fun i => M (φ i)) (fun i => g (φ i)) (fun i => hg (φ i)) (fun i => o (φ i)) hn
    (fun i => κ (φ i)) (fun i => hκ (φ i)) (hκzero.comp hφ.tendsto_atTop)
    (fun i => hRic (φ i)) (fun i => u (φ i)) (fun i => hu (φ i)) (fun i => hharm (φ i))
    (fun i => e (φ i)) (fun i => he (φ i)) hF S (hHaus.comp hφ.tendsto_atTop) happ
    (fun i => hGi (φ i)) (fun i => hG (φ i))
  exact ⟨φ, hφ, F, hF,
    lipschitzOnWith_euclidean_of_unit_combinations F (fun c hc => (hdir c hc).1),
    hdir, happ⟩
end DifferentialGeometry
