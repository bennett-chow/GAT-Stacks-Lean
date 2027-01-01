/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.LocalEnergyRecoverySequence
import CheegerColdingNaber.Geometry.Metric.RealizationUniformCollar
import CheegerColdingNaber.Analysis.Elliptic.LipschitzHarmonicUniformCollar

/-! Original harmonic source energy is bounded by each limiting boundary competitor. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- For a gradient-bounded original harmonic sequence, every Lipschitz limit
competitor in the same outer boundary class bounds the actual source energies
from above, up to a vanishing error. No unit Gram normalization, vanishing
Hessian energy, or convergence of the source energies is assumed. -/
theorem eventually_harmonic_energy_le_limit_boundary_pointwise_energy
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ q : ℝ, 0 < q → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 3)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (u : ∀ i, M i → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i) (riemannianBallOf (g i) (o i) 1))
    (hharm : ∀ i x, x ∈ riemannianBallOf (g i) (o i) 1 →
      laplacian (LeviCivita (g i)) (g i) (u i) x = 0)
    {L : ℝ} (hL : 0 ≤ L)
    (hgrad : ∀ᶠ i in atTop, ∀ x ∈ riemannianBallOf (g i) (o i) 1,
      normGradSqFun (g i) (u i) x ≤ L)
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) 1 → Z)
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    (S : TopologicalSpace.NonemptyCompacts Z) (O : Z)
    (hcenter : Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal 1
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 O))
    (hHaus : Tendsto (fun i => Metric.hausdorffDist (range (e i)) (S : Set Z))
      atTop (𝓝 0))
    {F H₀ : Z → ℝ} {A B : ℝ≥0} (hF : LipschitzWith A F) (hH : LipschitzWith B H₀)
    {r : ℝ} (hr : r < 1)
    (hag : ∀ z ∈ (S : Set Z), r ≤ dist O z → F z = H₀ z)
    (hclose : ∀ a : ℝ, 0 < a → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) 1, |u i x - H₀ (e i x)| < a)
    (ν : ProbabilityMeasure Z) (hνS : (ν : Measure Z) (S : Set Z) = 1) :
    letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) 1 (by norm_num)).map (e i))
      atTop (𝓝 ν) →
    ∀ a : ℝ, 0 < a → ∀ᶠ i in atTop,
      (∫ x in riemannianBallOf (g i) (o i) 1, normGradSqFun (g i) (u i) x
        ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 1) ≤
      (∫ z : S, (Metric.pointwiseLipschitz (F ∘ (Subtype.val : S → Z)) z).toReal ^ 2
        ∂((ν : Measure Z).comap Subtype.val)) + a := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  intro hν
  have hRicLocal : ∀ q : ℝ, 0 < q → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (3 * 1))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) := by
    simpa only [mul_one] using hRic
  obtain ⟨f, C, _, hf, hfclose, hupper⟩ :=
    exists_local_ricci_pointwise_energy_recovery_sequence
      M g hg o (by norm_num : (0 : ℝ) < 1) hRicLocal e he S hHaus ν hνS O F hF hν hcenter
  have hcollar := uniform_collar_convergence_of_realization_convergence M g o e he S O
    hcenter hHaus hF hH hr hag f u hfclose hclose
  let E₀ := ∫ z : S, (Metric.pointwiseLipschitz (F ∘ (Subtype.val : S → Z)) z).toReal ^ 2
    ∂((ν : Measure Z).comap Subtype.val)
  have hE₀ : 0 ≤ E₀ := integral_nonneg (fun _ => sq_nonneg _)
  have hRicUnit : ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 2)
        (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) := by
    filter_upwards [hRic 1 (by norm_num)] with i hi
    have hh := ricciBoundedBelowOn_mono
      (riemannianBallOf_mono (g i) (o i) (by norm_num : (2 : ℝ) ≤ 3)) hi
    simpa only [one_pow, mul_neg_one] using hh
  have hgap := tendsto_lipschitz_harmonic_uniform_collar_energy_positive_difference
    M g hg o hn (a := (1 - r) / 2) (by linarith) hRicUnit f u C hf hu hharm hL
    (B := E₀ + 1) (by linarith) hgrad (by
      have hrad : 1 - (1 - r) / 2 = (1 + r) / 2 := by ring
      simpa only [hrad] using hcollar) (hupper 1 (by norm_num))
  intro a ha
  filter_upwards [hgap.eventually_lt_const (show 0 < a / 2 by positivity),
    hupper (a / 2) (by positivity)] with i hi hj
  let energy (v : M i → ℝ) :=
    (∫ x in riemannianBallOf (g i) (o i) 1, normGradSqFun (g i) v x
      ∂riemannianVolumeMeasure I (M i) (g i)) /
      (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 1)
  change max 0 (energy (u i) - energy (f i)) < a / 2 at hi
  change energy (f i) ≤ E₀ + a / 2 at hj
  change energy (u i) ≤ E₀ + a
  have hh := le_max_right 0 (energy (u i) - energy (f i))
  linarith
end DifferentialGeometry
