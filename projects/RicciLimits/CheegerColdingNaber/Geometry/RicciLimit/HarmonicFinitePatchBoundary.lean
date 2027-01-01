/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.OriginalHarmonicBoundaryTransplant
import CheegerColdingNaber.Geometry.RicciLimit.IntrinsicPatchEnergySequence
import CheegerColdingNaber.Geometry.Metric.RealizationUniformCollar

/-! A measured variational lower bound from actual local Lipschitz envelopes. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Every fixed separated family of buffered target regions gives a genuine
variational lower bound for its finite local energy cost in the actual limit
measure. The source competitors and their energy estimates are constructed;
no continuous ambient slope envelope or source energy convergence is assumed. -/
theorem one_le_limit_finite_patch_boundary_energy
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
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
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
      ∀ x : riemannianClosedBallOf (g i) (o i) 1, |u i x - H₀ (e i x)| < ε)
    {ι : Type*} [Fintype ι] {d : ℝ≥0} (hd : 0 < d)
    (z : ι → Z) (radii buffers : ι → ℝ) (K : ι → ℝ≥0) (hKA : ∀ j, K j ≤ A)
    (hradii : ∀ j, radii j < buffers j)
    (hlocal : ∀ j, LipschitzOnWith (K j) F
      ((S : Set Z) ∩ Metric.closedBall (z j) (buffers j)))
    (hsep : ∀ j k, j ≠ k → ∀ x ∈ Metric.closedBall (z j) (radii j),
      ∀ y ∈ Metric.closedBall (z k) (radii k), (d : ℝ) ≤ dist x y)
    (ν : ProbabilityMeasure Z)
    (hbd : ∀ j, (ν : Measure Z) (frontier (Metric.ball (z j) (radii j))) = 0) :
    letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) 1 (by norm_num)).map (e i))
      atTop (𝓝 ν) →
    (∀ i, IntegrableOn (fun x => (normGradSqFun (g i) (u i) x - 1) ^ 2)
      (riemannianBallOf (g i) (o i) 2) (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i, (∫ x in riemannianBallOf (g i) (o i) 2,
      (normGradSqFun (g i) (u i) x - 1) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (κ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 2)) →
    1 ≤ (∑ j, (K j : ℝ) ^ 2 * (ν : Measure Z).real (Metric.ball (z j) (radii j))) +
      (A : ℝ) ^ 2 * (ν : Measure Z).real (⋃ j, Metric.ball (z j) (radii j))ᶜ := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  intro hν hGi hG
  obtain ⟨f, C, hC, hf, hfclose, hupper⟩ := exists_intrinsic_hausdorff_patch_energy_sequence
    M g hg o e he S hHaus hF hd z radii buffers K hKA hradii hlocal hsep ν hbd hν
  have hcollar := uniform_collar_convergence_of_realization_convergence
    M g o e he S O hcenter hHaus hF hH hr hag f u hfclose hclose
  let energy (v : ∀ i, M i → ℝ) (i : ℕ) :=
    (∫ x in riemannianBallOf (g i) (o i) 1, normGradSqFun (g i) (v i) x
      ∂riemannianVolumeMeasure I (M i) (g i)) /
      (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 1)
  have hEB : ∀ᶠ i in atTop, energy f i ≤ ((A : ℝ) + 1) ^ 2 := by
    filter_upwards [hC.eventually (gt_mem_nhds (by linarith : (A : ℝ) < A + 1))] with i hi
    have hfinite := (riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i)
      (by norm_num : (0 : ℝ) < 1)).2
    have hb := normalized_integral_normGradSq_le_lipschitz_sq (g i) (hf i) hfinite
    change energy f i ≤ (C i : ℝ) ^ 2 at hb
    nlinarith [(C i).coe_nonneg, A.coe_nonneg]
  have hgap := tendsto_original_lipschitz_harmonic_uniform_collar_energy_positive_difference
    M g hg o hn (a := (1 - r) / 2) (by linarith) κ hκ hκzero hRic f u C hf hu hharm
    (by
      have hrad : 1 - (1 - r) / 2 = (1 + r) / 2 := by ring
      simpa only [hrad] using hcollar)
    (sq_nonneg ((A : ℝ) + 1)) hGi hG hEB
  have hmean := tendsto_original_unit_ball_mean_energy M g hg o κ hκ hκzero hRic u hu hGi hG
  let cost : ℝ := (∑ j, (K j : ℝ) ^ 2 * (ν : Measure Z).real (Metric.ball (z j) (radii j))) +
    (A : ℝ) ^ 2 * (ν : Measure Z).real (⋃ j, Metric.ball (z j) (radii j))ᶜ
  by_contra hbad
  have hcost : cost < 1 := lt_of_not_ge hbad
  let ε := (1 - cost) / 4
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨i, hi, hj, hk⟩ := ((hmean.eventually (lt_mem_nhds (by linarith : 1 - ε < (1 : ℝ)))).and
    ((hgap.eventually (gt_mem_nhds hε)).and (hupper ε hε))).exists
  change 1 - ε < energy u i at hi
  change max 0 (energy u i - energy f i) < ε at hj
  change energy f i ≤ cost + ε at hk
  have hle := le_max_right 0 (energy u i - energy f i)
  dsimp only [ε] at hi hj hk
  linarith
end DifferentialGeometry
