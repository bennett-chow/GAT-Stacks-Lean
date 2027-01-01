/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.RiemannianCheegerRecovery
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.RicciLimit.PointedCompactness

/-! Actual smooth finite-energy recovery on a normalized Ricci-limit exhaustion.
The imported measured compactness construction supplies one subsequence and
its approximation maps. Every strictly smaller positive-radius observation
admits smooth compact recovery in the larger source ball. The same maps give
scalar graph-law and squared-norm convergence, with the sharp Cheeger-energy
upper bound. No noncollapse, energy lower bound or singular quadraticity is assumed. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Metric
open scoped Manifold ContDiff Topology NNReal ENNReal BoundedContinuousFunction ProbabilityTheory
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
open Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Every smaller-ball observation of one actual normalized Ricci-limit
exhaustion admits smooth recovery of its full finite Cheeger-energy domain.
The source indices, unit-volume normalization and approximation maps are retained. -/
theorem exists_riemannian_exhaustion_with_cheegerEnergy_recovery
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q : ℝ} (hq : 0 ≤ q) (R : ℕ → ℝ) (hR : ∀ m, 1 < R m) (hmono : StrictMono R)
    (hRtop : Tendsto R atTop atTop)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    ∃ ι : ℕ → ℕ, StrictMono ι ∧
      ∃ (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y),
        let : MeasurableSpace Y := borel Y
        let : BorelSpace Y := ⟨rfl⟩
        ∃ (z : Y) (ν : Measure Y) (νR : ℕ → FiniteMeasure Y)
          (F : ∀ m i, riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m) → Y)
          (δ : ℕ → ℕ → ℝ),
          IsLocallyFiniteMeasure ν ∧ ν.support = univ ∧ ν (Metric.ball z 1) = 1 ∧
          (∀ m, (νR m : Measure Y) = ν.restrict (Metric.ball z (R m))) ∧
          (∀ m i, Measurable (F m i)) ∧
          (∀ m i, F m i ⟨o (ι i), by
            change riemannianEDistOf (g (ι i)) (o (ι i)) (o (ι i)) ≤ ENNReal.ofReal (R m)
            rw [riemannianEDistOf_self]; exact bot_le⟩ = z) ∧
          (∀ m i, 0 < δ m i) ∧ (∀ m, Tendsto (δ m) atTop (𝓝 0)) ∧
          (∀ m i x, F m i x ∈ Metric.closedBall z (R m)) ∧
          (∀ m i x y, |dist (F m i x) (F m i y) -
            (riemannianEDistOf (g (ι i)) (x : M (ι i)) (y : M (ι i))).toReal| ≤
              2 * δ m i) ∧
          (∀ m i y, y ∈ Metric.ball z (R m) → ∃ x, dist (F m i x) y ≤ 2 * δ m i) ∧
          (∀ m, Tendsto (fun i =>
            (riemannianVolumeMeasure I (M (ι i)) (g (ι i))
              (riemannianBallOf (g (ι i)) (o (ι i)) (R m)) /
              riemannianVolumeMeasure I (M (ι i)) (g (ι i))
                (riemannianBallOf (g (ι i)) (o (ι i)) 1)).toNNReal •
              ((riemannianBallProbability (g (ι i)) (hg (ι i)) (o (ι i)) (R m)
                (zero_lt_one.trans (hR m))).map (F m i)).toFiniteMeasure)
            atTop (𝓝 (νR m))) ∧
          ∀ (m : ℕ) (r : ℝ) (hr : 0 < r) (hrR : r < R m),
          let σ (i : ℕ) : FiniteMeasure (riemannianClosedBallOf (g (ι i)) (o (ι i)) r) :=
            (riemannianVolumeMeasure I (M (ι i)) (g (ι i))
              (riemannianBallOf (g (ι i)) (o (ι i)) r) /
              riemannianVolumeMeasure I (M (ι i)) (g (ι i))
                (riemannianBallOf (g (ι i)) (o (ι i)) 1)).toNNReal •
              (riemannianBallProbability (g (ι i)) (hg (ι i)) (o (ι i)) r hr).toFiniteMeasure
          let G (i : ℕ) := F m i ∘ Set.inclusion (show
            riemannianClosedBallOf (g (ι i)) (o (ι i)) r ⊆
              riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m) from
              fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hrR.le))
          let μ := (νR m).restrict (Metric.ball z r)
          Tendsto (fun i => (σ i).map (G i)) atTop (𝓝 μ) ∧
          ∀ u : Lp ℝ 2 (μ : Measure Y), cheegerEnergy (μ : Measure Y) u ≠ (⊤ : ℝ≥0∞) →
          ∃ (v : Y → ℝ) (_ : Measurable v) (_ : (u : Y → ℝ) =ᵐ[(μ : Measure Y)] v)
            (w : ∀ i, M (ι i) → ℝ),
            (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (w i)) ∧ (∀ i, HasCompactSupport (w i)) ∧
            (∀ i, tsupport (w i) ⊆ riemannianBallOf (g (ι i)) (o (ι i)) (R m)) ∧
            (∀ i, Integrable (fun x : riemannianClosedBallOf (g (ι i)) (o (ι i)) r => w i x ^ 2)
              (σ i : Measure _)) ∧
            Tendsto (fun i => ∫ x : riemannianClosedBallOf (g (ι i)) (o (ι i)) r,
              w i x ^ 2 ∂(σ i : Measure _)) atTop (𝓝 (‖u‖ ^ 2)) ∧
            (∀ i, Integrable (fun x : riemannianClosedBallOf (g (ι i)) (o (ι i)) r =>
              normGradSqFun (g (ι i)) (w i) x) (σ i : Measure _)) ∧
            (∀ ε > 0, ∀ᶠ i in atTop,
              (∫ x : riemannianClosedBallOf (g (ι i)) (o (ι i)) r,
                normGradSqFun (g (ι i)) (w i) x ∂(σ i : Measure _)) ≤
                  2 * (cheegerEnergy (μ : Measure Y) u).toReal + ε) ∧
            Tendsto (fun i => (σ i).map (fun x => (G i x, w i x))) atTop
              (𝓝 (μ.map (fun y => (y, v y)))) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  obtain ⟨ι, hι, Y, mY, pY, hex⟩ :=
    exists_normalized_riemannian_exhaustion_with_comparison_family M g hg o hq R hR hmono
      hRtop hRic (∅ : Set ℝ) (by simp) (by simp)
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨z, ν, νR, F, δ, ε, hloc, hs, hu, hνR, hFm, hbase, hδ, hδlim,
    hFb, hdist, hdense, _, _, hweak, hsmall, _⟩ := hex
  refine ⟨ι, hι, Y, mY, pY, z, ν, νR, F, δ, hloc, hs, hu, hνR, hFm, hbase,
    hδ, hδlim, hFb, hdist, hdense, hweak, ?_⟩
  intro m r hr hrR
  let σ (i : ℕ) : FiniteMeasure (riemannianClosedBallOf (g (ι i)) (o (ι i)) r) :=
    (riemannianVolumeMeasure I (M (ι i)) (g (ι i))
      (riemannianBallOf (g (ι i)) (o (ι i)) r) /
      riemannianVolumeMeasure I (M (ι i)) (g (ι i))
        (riemannianBallOf (g (ι i)) (o (ι i)) 1)).toNNReal •
      (riemannianBallProbability (g (ι i)) (hg (ι i)) (o (ι i)) r hr).toFiniteMeasure
  let G (i : ℕ) := F m i ∘ Set.inclusion (show
    riemannianClosedBallOf (g (ι i)) (o (ι i)) r ⊆
      riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m) from
      fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hrR.le))
  let μ := (νR m).restrict (Metric.ball z r)
  have hG (i : ℕ) : Measurable (G i) := (hFm m i).comp (measurable_inclusion _)
  have hσ : Tendsto (fun i => (σ i).map (G i)) atTop (𝓝 μ) := by
    convert hsmall m r hr hrR using 1
    funext i
    rw [show σ i = _ from rfl, FiniteMeasure.map_smul _ (hG i).aemeasurable]
    rfl
  have hμeq : (μ : Measure Y) = ν.restrict (Metric.ball z r) := by
    rw [show (μ : Measure Y) = (νR m : Measure Y).restrict (Metric.ball z r) from rfl,
      hνR m, Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
      inter_eq_left.mpr (Metric.ball_subset_ball hrR.le)]
  have hμne : μ ≠ 0 := by
    intro hzero
    have hz : ν (Metric.ball z r) = 0 := by
      have hh := congrArg (fun ξ : FiniteMeasure Y => (ξ : Measure Y) univ) hzero
      simpa [hμeq] using hh
    have hpos := (Measure.mem_support_iff_forall z).mp
      (show z ∈ ν.support by rw [hs]; trivial) (Metric.ball z r) (Metric.ball_mem_nhds z hr)
    exact hpos.ne' hz
  have hcarry : ∀ᵐ y ∂(μ : Measure Y), y ∈ Metric.ball z r := by
    rw [hμeq]
    exact ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hdlim : Tendsto (fun i => 2 * δ m i) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hδlim m).const_mul 2
  refine ⟨hσ, ?_⟩
  intro u henergy
  exact exists_riemannian_smooth_cheegerEnergy_recovery
    (fun i => M (ι i)) (fun i => g (ι i)) (fun i => hg (ι i)) (fun i => o (ι i)) z
    hr hrR (fun i => 2 * δ m i) (fun i => mul_nonneg (by norm_num) (hδ m i).le)
    hdlim (F m) (hbase m) (hdist m) (hdense m) (hFm m) μ hμne hσ hcarry u henergy

end RicciFlow.Analysis.Estimates
