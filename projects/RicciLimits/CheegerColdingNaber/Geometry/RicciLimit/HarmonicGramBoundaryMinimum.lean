/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.OriginalHarmonicBoundaryMinimum
import CheegerColdingNaber.Geometry.RicciLimit.OriginalOptimalRestriction
import CheegerColdingNaber.Topology.RealizationFiniteCombination
import CheegerColdingNaber.Topology.MetricSpace.LipschitzScalarCombination
import CheegerColdingNaber.Geometry.Metric.GradientCombinationIntegral
import CheegerColdingNaber.Geometry.Operator.LocalHarmonicCombination

/-! Unit harmonic combinations minimize the actual canonical boundary energy. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Every fixed unit combination of the actual harmonic coordinate limits
minimizes the canonical extended relaxed energy against every L2 competitor
with the same values outside a strictly inner ball. All B8 inputs and original
measure, convergence maps and center are retained. -/
theorem unit_boundary_energy_minimum_of_harmonic_gram_limit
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
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) 1 → Z)
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    {F : Fin k → Z → ℝ} (hF : ∀ j, LipschitzWith 1 (F j))
    (S : TopologicalSpace.NonemptyCompacts Z)
    (hHaus : Tendsto (fun i => Metric.hausdorffDist (range (e i)) (S : Set Z))
      atTop (𝓝 0))
    (hclose : ∀ j, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) 1,
        |u i j x - u i j (o i) - F j (e i x)| < ε)
    (ν : ProbabilityMeasure Z) (hνS : (ν : Measure Z) (S : Set Z) = 1) (O : Z)
    (hcenter : Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal 1
      rw [riemannianEDistOf_self]
      exact bot_le⟩) atTop (𝓝 O)) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) 1 (by norm_num)).map (e i))
      atTop (𝓝 ν) →
    (∀ i j l, IntegrableOn (fun x =>
      ((g i).inner x (gradFun (g i) (u i j) x) (gradFun (g i) (u i l) x) -
        if j = l then 1 else 0) ^ 2) (riemannianBallOf (g i) (o i) 8)
      (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i j l, (∫ x in riemannianBallOf (g i) (o i) 8,
      ((g i).inner x (gradFun (g i) (u i j) x) (gradFun (g i) (u i l) x) -
        if j = l then 1 else 0) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (κ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 8)) →
    ∀ c : Fin k → ℝ, (∑ j, c j ^ 2) = 1 →
      LipschitzOnWith 1 (fun x => ∑ j, c j * F j x) (S : Set Z) ∧
      ∀ f : Lp ℝ 2 ((ν : Measure Z).comap (Subtype.val : S → Z)),
        ∀ r : ℝ, r < 1 →
        (∀ᵐ z : S ∂((ν : Measure Z).comap (Subtype.val : S → Z)),
          r ≤ dist (z : Z) O → f z = ∑ j, c j * F j z) →
        1 ≤ relaxedSlopeEnergy ((ν : Measure Z).comap (Subtype.val : S → Z)) f := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  intro hν hGi hG c hc
  have hk : 1 ≤ k := by
    by_contra hn'
    have hk0 : k = 0 := by omega
    subst k
    simp at hc
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hU (i : ℕ) : IsOpen (riemannianBallOf (g i) (o i) 8) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hs (i : ℕ) := contMDiffOn_harmonic_combination (g i) (u i) (hU i) (hu i) (hharm i) c
  have herror (i : ℕ) := integral_gradient_combination_error_sq_le (g i) (u i) (hU i)
    (hu i) (riemannianVolumeMeasure I (M i) (g i)) (hGi i) (hG i) c hc
  have hRic' : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 8)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((k : ℝ) * κ i)) / 16) := by
    intro i x hx v
    apply le_trans _ (hRic i x hx v)
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg (g i) x v)
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 16)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    nlinarith [hκ i]
  have hcomb := uniform_realization_convergence_finset_combination e
    (fun i j x => u i j x - u i j (o i)) F hclose c
  have hclose' : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) 1,
        |(∑ j, c j * u i j x) - (∑ j, c j * u i j (o i)) -
          ∑ j, c j * F j (e i x)| < ε := by
    simpa only [mul_sub, Finset.sum_sub_distrib] using hcomb
  exact boundary_energy_minimum_of_original_centered_harmonic_limit M g hg o hn
    (fun i => (k : ℝ) * κ i) (fun i => mul_nonneg (Nat.cast_nonneg _) (hκ i))
    (by simpa only [mul_zero] using hκzero.const_mul (k : ℝ)) hRic'
    (fun i x => ∑ j, c j * u i j x) (fun i => (hs i).1) (fun i => (hs i).2)
    e he (LipschitzWith.finset_scalar_combination hF c) S hHaus hclose' ν hνS O hcenter hν
    (fun i => (herror i).1) (fun i => (herror i).2)
end DifferentialGeometry
