/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.ScalarVarianceEnergy
import RicciFlow.Analysis.Estimates.VanishingVariance

/-! Zero original-source gradient energy forces local constancy of the actual
continuous strong scalar limit. The limit observation remains the restriction
of the full-support measure, and all source normalizations remain explicit. -/

noncomputable section
namespace RicciFlow.Analysis.Estimates
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal ProbabilityTheory BoundedContinuousFunction
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
open Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- A continuous strong scalar limit is constant on the inner ball if the
original outer-ball source energies have zero liminf. The observed limit measure
is the restriction of an actual full-support locally finite measure. -/
theorem scalar_limit_eqOn_of_source_energy_liminf_zero
    (M : ℕ → Type*) [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
    [∀ n, IsManifold I ∞ (M n)] [∀ n, T2Space (M n)]
    [∀ n, T2Space (TangentBundle I (M n))] [∀ n, SigmaCompactSpace (M n)]
    [∀ n, ConnectedSpace (M n)]
    (g : ∀ n, SmoothRiemannianMetric I (M n)) (hg : ∀ n, RiemannianMetricComplete (g n))
    (hn : 2 ≤ Module.finrank ℝ E) {q : ℝ} (hq : 0 ≤ q)
    (hRic : ∀ n, RicciBoundedBelow (g n)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (o : ∀ n, M n) {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (z : Y)
    (μ : Measure Y) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {r ρ : ℝ} (hr : 0 < r) (h3rρ : 3 * r < ρ)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (F : ∀ n, riemannianClosedBallOf (g n) (o n) (3 * r) → Y)
    (hbase : ∀ n, F n ⟨o n, by
      change riemannianEDistOf (g n) (o n) (o n) ≤ ENNReal.ofReal (3 * r)
      rw [riemannianEDistOf_self]; exact bot_le⟩ = z)
    (hdist : ∀ n (x y : riemannianClosedBallOf (g n) (o n) (3 * r)),
      |dist (F n x) (F n y) - (riemannianEDistOf (g n) (x : M n) y).toReal| ≤ δ n)
    (f : ∀ n, M n → ℝ)
    (hf : ∀ n, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f n) (riemannianBallOf (g n) (o n) ρ)) :
    let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
    let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
    let σ (n : ℕ) : FiniteMeasure (riemannianClosedBallOf (g n) (o n) (3 * r)) :=
      (riemannianVolumeMeasure I (M n) (g n) (riemannianBallOf (g n) (o n) (3 * r)) /
        riemannianVolumeMeasure I (M n) (g n) (riemannianBallOf (g n) (o n) 1)).toNNReal •
        (riemannianBallProbability (g n) (hg n) (o n) (3 * r) (by positivity)).toFiniteMeasure
    (∀ n, Measurable (F n)) → ∀ (ν : FiniteMeasure Y),
    Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 ν) →
    (ν : Measure Y) = μ.restrict (Metric.ball z (3 * r)) →
    (ν : Measure Y) (Metric.sphere z r) = 0 → ν (Metric.ball z r) ≠ 0 →
    ∀ (u : Y → ℝ), Continuous u → MemLp u 2 (ν : Measure Y) →
    (∀ ψ : Y →ᵇ ℝ, Tendsto
      (fun n => ∫ x : riemannianClosedBallOf (g n) (o n) (3 * r),
        f n x * ψ (F n x) ∂(σ n : Measure _)) atTop
      (𝓝 (∫ y, u y * ψ y ∂(ν : Measure Y)))) →
    Tendsto (fun n => ∫ x : riemannianClosedBallOf (g n) (o n) (3 * r),
      f n x ^ 2 ∂(σ n : Measure _)) atTop (𝓝 (∫ y, u y ^ 2 ∂(ν : Measure Y))) →
    Filter.liminf (fun n => ENNReal.ofReal
      (∫ x : riemannianClosedBallOf (g n) (o n) (3 * r), normGradSqFun (g n) (f n) x
        ∂(σ n : Measure _))) atTop = 0 →
    EqOn u (fun _ => u z) (Metric.ball z r) := by
  let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
  let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
  dsimp only
  intro hFm ν hweak hν hs hpos u hu hum hpair hnorm hzero
  have hvar := scalar_variance_div_poincare_le_liminf_source_energy M g hg hn hq hRic o z
    hr h3rρ δ hδ F hbase hdist f hf hFm ν hweak hs hpos u hu.measurable hum hpair hnorm
  rw [hzero] at hvar
  let c := (∫ x in Metric.ball z r, u x ∂(ν : Measure Y)) / (ν (Metric.ball z r) : ℝ)
  have hvar0 : ∫ y in Metric.ball z r, (u y - c) ^ 2 ∂(ν : Measure Y) = 0 := by
    have hnonpos := ENNReal.ofReal_eq_zero.mp (le_antisymm hvar bot_le)
    have hP : 0 < 8 * r ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) := by positivity
    have hle := (div_le_iff₀ hP).mp hnonpos
    rw [zero_mul] at hle
    exact le_antisymm hle (integral_nonneg fun _ => sq_nonneg _)
  have hrestrict : (ν : Measure Y).restrict (Metric.ball z r) =
      μ.restrict (Metric.ball z r) := by
    rw [hν, Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
      inter_eq_left.mpr (Metric.ball_subset_ball (by linarith : r ≤ 3 * r))]
  have hμvar : ∫ y in Metric.ball z r, (u y - c) ^ 2 ∂μ = 0 := by
    simpa only [hrestrict] using hvar0
  have heq := eqOn_const_of_integral_sub_sq_eq_zero z r c hu.continuousOn hμvar
  intro y hy
  exact (heq hy).trans (heq (Metric.mem_ball_self hr)).symm

end RicciFlow.Analysis.Estimates
