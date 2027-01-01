/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.OriginalUnitEnergyMeanLimit
import CheegerColdingNaber.Geometry.Metric.IntrinsicCollarTransplant
import CheegerColdingNaber.Analysis.Elliptic.OriginalHarmonicUniformCollar
import CheegerColdingNaber.Analysis.Sobolev.LipschitzMeanEnergy

/-! Constructed competitors in a genuine compact-limit boundary class. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- An actual compact-limit competitor agreeing with the harmonic limit near
the boundary is transplanted to globally intrinsic Lipschitz source functions.
Their actual energies asymptotically dominate the harmonic source energies,
and their normalized unit-ball energies have lower limit at least one.
Neither transplanted competitors nor their energy comparison are assumptions. -/
theorem exists_original_harmonic_boundary_transplants
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i)))
    (u : ∀ i, M i → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i) (riemannianBallOf (g i) (o i) 2))
    (hharm : ∀ i x, x ∈ riemannianBallOf (g i) (o i) 2 →
      laplacian (LeviCivita (g i)) (g i) (u i) x = 0)
    {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) 1 → Z)
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    (S : TopologicalSpace.NonemptyCompacts Z) (O : Z)
    (hcenter : Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal 1
      rw [riemannianEDistOf_self]
      exact bot_le⟩) atTop (𝓝 O))
    (hHaus : Tendsto (fun i => Metric.hausdorffDist (range (e i)) (S : Set Z))
      atTop (𝓝 0))
    {F H₀ : Z → ℝ} {A B : ℝ≥0} (hF : LipschitzWith A F) (hH : LipschitzWith B H₀)
    {r : ℝ} (hr : r < 1)
    (hag : ∀ z ∈ (S : Set Z), r ≤ dist O z → F z = H₀ z)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) 1, |u i x - H₀ (e i x)| < ε) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    (∀ i, IntegrableOn (fun x => (normGradSqFun (g i) (u i) x - 1) ^ 2)
      (riemannianBallOf (g i) (o i) 2) (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i, (∫ x in riemannianBallOf (g i) (o i) 2,
      (normGradSqFun (g i) (u i) x - 1) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (κ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 2)) →
    let energy (v : ∀ i, M i → ℝ) (i : ℕ) :=
      (∫ x in riemannianBallOf (g i) (o i) 1, normGradSqFun (g i) (v i) x
        ∂riemannianVolumeMeasure I (M i) (g i)) /
          (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 1)
    ∃ f : ∀ i, M i → ℝ,
      (∀ i x y, edist (f i x) (f i y) ≤ (A : ℝ≥0∞) * riemannianEDistOf (g i) x y) ∧
      (∀ i (x : riemannianClosedBallOf (g i) (o i) 1), f i x = F (e i x)) ∧
      (∀ i, IntegrableOn (normGradSqFun (g i) (f i)) (riemannianBallOf (g i) (o i) 1)
        (riemannianVolumeMeasure I (M i) (g i)) ∧ energy f i ≤ (A : ℝ) ^ 2) ∧
      Tendsto (fun i => max 0 (energy u i - energy f i)) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, 1 - ε ≤ energy f i := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  intro hGi hG energy
  obtain ⟨f, hf, heq, herr⟩ := exists_intrinsic_lipschitz_collar_transplant
    M g o e he S O hcenter hHaus hF hH hr hag u hclose
  have hfinite (i : ℕ) := (riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i)
    (by norm_num : (0 : ℝ) < 1)).2
  have hEi (i : ℕ) := integrableOn_normGradSq_lipschitz_of_measure_ne_top
    (g i) (hf i) (hfinite i)
  have hEB (i : ℕ) : energy f i ≤ (A : ℝ) ^ 2 :=
    normalized_integral_normGradSq_le_lipschitz_sq (g i) (hf i) (hfinite i)
  have hgap := tendsto_original_lipschitz_harmonic_uniform_collar_energy_positive_difference
    M g hg o hn (a := (1 - r) / 2) (by linarith) κ hκ hκzero hRic f u
    (fun _ => A) hf hu hharm (by
      have hrad : 1 - (1 - r) / 2 = (1 + r) / 2 := by ring
      simpa only [hrad] using herr)
    (sq_nonneg (A : ℝ)) hGi hG (Eventually.of_forall hEB)
  have hmean := tendsto_original_unit_ball_mean_energy M g hg o κ hκ hκzero hRic u hu hGi hG
  refine ⟨f, hf, heq, fun i => ⟨hEi i, hEB i⟩, hgap, ?_⟩
  intro ε hε
  filter_upwards [hmean.eventually (lt_mem_nhds (by linarith : 1 - ε / 2 < (1 : ℝ))),
    hgap.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))] with i hi hj
  change 1 - ε / 2 < energy u i at hi
  change max 0 (energy u i - energy f i) < ε / 2 at hj
  have hh := le_max_right 0 (energy u i - energy f i)
  linarith
end DifferentialGeometry
