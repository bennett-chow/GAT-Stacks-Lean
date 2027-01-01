/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.LocalEnergyRecoverySequence
import CheegerColdingNaber.Geometry.RicciLimit.OriginalHarmonicBoundaryTransplant
import CheegerColdingNaber.Geometry.Metric.RealizationUniformCollar
import CheegerColdingNaber.Geometry.RicciLimit.RealizationEnergyEnvelopeLimit

/-! A variational lower bound for actual intrinsic pointwise upper-slope energy. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Every Lipschitz competitor agreeing with the original harmonic limit on a
fixed outer collar has intrinsic squared upper-slope energy at least one. The
same normalized limit measure, source embeddings and coordinate sequence are
used throughout. Source recovery and collar energy comparison are constructed.
This is a Lipschitz variational statement, not a minimal-weak-gradient identity. -/
theorem one_le_limit_integral_pointwise_lipschitz_boundary
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 3)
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
    (ν : ProbabilityMeasure Z) (hνS : (ν : Measure Z) (S : Set Z) = 1) :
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
    1 ≤ ∫ z : S, (Metric.pointwiseLipschitz (F ∘ (Subtype.val : S → Z)) z).toReal ^ 2
      ∂((ν : Measure Z).comap Subtype.val) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  intro hν hGi hG
  have hRic2 (i : ℕ) : ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i)) :=
    ricciBoundedBelowOn_mono (riemannianBallOf_mono (g i) (o i) (by norm_num)) (hRic i)
  have hRicLocal : ∀ q : ℝ, 0 < q → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (3 * 1))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) := by
    intro q hq
    filter_upwards [hκzero.eventually (gt_mem_nhds (sq_pos_of_pos hq))] with i hi
    intro x hx v
    have hc : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)) ≤
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i) := by
      have hd : (0 : ℝ) ≤ (Module.finrank ℝ E - 1 : ℕ) := Nat.cast_nonneg _
      nlinarith
    exact (mul_le_mul_of_nonneg_right hc (metric_inner_self_nonneg (g i) x v)).trans
      (hRic i x (by simpa only [mul_one] using hx) v)
  obtain ⟨f, C, _, hf, hfclose, hupper⟩ :=
    exists_local_ricci_pointwise_energy_recovery_sequence
      M g hg o (by norm_num : (0 : ℝ) < 1) hRicLocal e he S hHaus ν hνS O F hF hν hcenter
  have hcollar := uniform_collar_convergence_of_realization_convergence M g o e he S O
    hcenter hHaus hF hH hr hag f u hfclose hclose
  let E₀ := ∫ z : S, (Metric.pointwiseLipschitz (F ∘ (Subtype.val : S → Z)) z).toReal ^ 2
    ∂((ν : Measure Z).comap Subtype.val)
  have hE0 : 0 ≤ E₀ := integral_nonneg (fun _ => sq_nonneg _)
  have hgap := tendsto_original_lipschitz_harmonic_uniform_collar_energy_positive_difference
    M g hg o hn (a := (1 - r) / 2) (by linarith) κ hκ hκzero hRic2 f u C hf hu hharm
    (by
      have hrad : 1 - (1 - r) / 2 = (1 + r) / 2 := by ring
      simpa only [hrad] using hcollar)
    (B := E₀ + 1) (by linarith) hGi hG (hupper 1 (by norm_num))
  have hmean := tendsto_original_unit_ball_mean_energy M g hg o κ hκ hκzero hRic2 u hu hGi hG
  by_contra hbad
  have hE : E₀ < 1 := lt_of_not_ge hbad
  let ε := (1 - E₀) / 4
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨i, hi, hj, hk⟩ := ((hmean.eventually (lt_mem_nhds (by linarith : 1 - ε < (1 : ℝ)))).and
    ((hgap.eventually (gt_mem_nhds hε)).and (hupper ε hε))).exists
  let energy (v : M i → ℝ) :=
    (∫ x in riemannianBallOf (g i) (o i) 1, normGradSqFun (g i) v x
      ∂riemannianVolumeMeasure I (M i) (g i)) /
      (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 1)
  change 1 - ε < energy (u i) at hi
  change max 0 (energy (u i) - energy (f i)) < ε at hj
  change energy (f i) ≤ E₀ + ε at hk
  have hh := le_max_right 0 (energy (u i) - energy (f i))
  dsimp only [ε] at hi hj hk
  linarith
end DifferentialGeometry
