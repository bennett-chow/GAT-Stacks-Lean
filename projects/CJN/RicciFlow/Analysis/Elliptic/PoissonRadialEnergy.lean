/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.PoissonEnergyLowerBound
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
import RicciFlow.Analysis.Estimates.TangentPairingEnergy

/-! Explicit radial cutoffs turn limiting inner-ball mass into a quantitative
lower bound for original source Poisson energy. No test function remains in the
conclusion, and no varying-space energy lower-semicontinuity is assumed. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology NNReal ENNReal ProbabilityTheory BoundedContinuousFunction

namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
  Geometry.Riemannian
open RicciFlow.Analysis.Estimates
open scoped ENNReal NNReal ProbabilityTheory BoundedContinuousFunction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- An explicit radial cutoff gives a geometric source-energy lower bound in
terms of the limiting inner-ball mass. No arbitrary test function remains. -/
theorem poisson_forcing_sq_mul_ball_mass_le_liminf_energy
    (M : ℕ → Type*) [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
    [∀ n, IsManifold I ∞ (M n)] [∀ n, T2Space (M n)]
    [∀ n, T2Space (TangentBundle I (M n))] [∀ n, SigmaCompactSpace (M n)]
    [∀ n, ConnectedSpace (M n)]
    (g : ∀ n, SmoothRiemannianMetric I (M n)) (hg : ∀ n, RiemannianMetricComplete (g n))
    (o : ∀ n, M n) {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (z : Y)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (F : ∀ n, riemannianClosedBallOf (g n) (o n) R → Y)
    (hbase : ∀ n, F n ⟨o n, by
      change riemannianEDistOf (g n) (o n) (o n) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩ = z)
    (hdist : ∀ n (x y : riemannianClosedBallOf (g n) (o n) R),
      |dist (F n x) (F n y) - (riemannianEDistOf (g n) (x : M n) y).toReal| ≤ δ n)
    (u : ∀ n, M n → ℝ)
    (hu : ∀ n, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u n) (riemannianBallOf (g n) (o n) R))
    (c : ℕ → ℝ) {cLim : ℝ} (hc : Tendsto c atTop (𝓝 cLim))
    (hΔ : ∀ n x, x ∈ riemannianBallOf (g n) (o n) R →
      laplacian (LeviCivita (g n)) (g n) (u n) x = c n)
    (w : ℕ → ℝ≥0) :
    let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
    let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
    let σ (n : ℕ) := w n •
      (riemannianBallProbability (g n) (hg n) (o n) R (hr.trans hrR)).toFiniteMeasure
    (∀ n, Measurable (F n)) → ∀ (ν : FiniteMeasure Y),
    Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 ν) →
    (∀ n, Integrable (fun x : riemannianClosedBallOf (g n) (o n) R =>
      normGradSqFun (g n) (u n) x) (σ n : Measure _)) →
    0 < ν.mass →
    ENNReal.ofReal ((cLim * (ν (Metric.ball z (r / 2)) : ℝ)) ^ 2 /
      ((2 / r) ^ 2 * ν.mass)) ≤
      Filter.liminf (fun n => ENNReal.ofReal
        (∫ x : riemannianClosedBallOf (g n) (o n) R, normGradSqFun (g n) (u n) x
          ∂(σ n : Measure _))) atTop := by
  let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
  let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
  dsimp only
  intro hFm ν hweak hEi hmass
  obtain ⟨χ, hχLip, hχc, hχs, hχ01, hχone⟩ := exists_lipschitz_radial_cutoff z
    (show r / 2 < r by linarith) (isCompact_closedBall z r)
  let φ : Y →ᵇ ℝ := ofCompactSupport χ hχLip.continuous hχc
  have hL : (Real.toNNReal (1 / (r - r / 2)) : ℝ) = 2 / r := by
    rw [Real.coe_toNNReal _ (le_of_lt (one_div_pos.mpr (by linarith)))]
    field_simp
    ring
  have hmean : (ν (Metric.ball z (r / 2)) : ℝ) ≤ ∫ y, φ y ∂(ν : Measure Y) := by
    have hmono : ∫ y, (Metric.ball z (r / 2)).indicator (fun _ => (1 : ℝ)) y ∂(ν : Measure Y) ≤
        ∫ y, φ y ∂(ν : Measure Y) := by
      apply integral_mono
        ((integrable_const (μ := (ν : Measure Y)) (1 : ℝ)).indicator
          Metric.isOpen_ball.measurableSet) (φ.integrable (μ := (ν : Measure Y)))
      intro y
      by_cases hy : y ∈ Metric.ball z (r / 2)
      · rw [Set.indicator_of_mem hy]
        exact le_of_eq (hχone y (Metric.ball_subset_closedBall hy)).symm
      · rw [Set.indicator_of_notMem hy]
        exact (hχ01 y).1
    simpa only [integral_indicator_const (1 : ℝ) Metric.isOpen_ball.measurableSet,
      smul_eq_mul, mul_one, FiniteMeasure.measureReal_eq_coe_coeFn] using hmono
  have hden : 0 < (2 / r) ^ 2 * (ν.mass : ℝ) := by positivity
  have hh := poisson_forcing_sq_div_lipschitz_energy_le_liminf M g hg o z
    (r := r) (a := (r + R) / 2) (b := ((r + R) / 2 + R) / 2)
    (by linarith) (hr.trans hrR) (by linarith) (by linarith) (by linarith)
    δ hδ hδlim F hbase hdist u hu c hc hΔ w φ hχLip hχs hFm ν hweak hEi
    (by simpa only [hL] using hden)
  simp only [hL] at hh
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hh
  apply div_le_div_of_nonneg_right _ hden.le
  rw [mul_pow, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg cLim)
  exact pow_le_pow_left₀ (by positivity) hmean 2

end RicciFlow.Analysis.Elliptic
