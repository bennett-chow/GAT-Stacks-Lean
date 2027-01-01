/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.MeasuredCheegerPoincare
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.RicciLimit.PointedCompactness

/-! The actual normalized Ricci-limit exhaustion satisfies local Poincare
for the full finite Cheeger-energy domain on each threefold buffered ball.
The original subsequence and distance approximation maps give the observed
measure limits. Full support supplies positive inner mass and the imported
sphere-nullness supplies the required localization. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal ProbabilityTheory BoundedContinuousFunction

namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
open Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- One actual normalized Ricci-limit exhaustion satisfies the local Poincare
estimate for every finite-energy function on each threefold buffered ball. -/
theorem exists_riemannian_exhaustion_with_cheegerPoincare
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {q : ℝ} (hq : 0 ≤ q) (R : ℕ → ℝ)
    (hR : ∀ m, 1 < R m) (hmono : StrictMono R)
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
          ∀ (m : ℕ) (r : ℝ), 0 < r → 3 * r < R m →
          let μ := (νR m).restrict (Metric.ball z (3 * r))
          ∀ u : Lp ℝ 2 (μ : Measure Y), cheegerEnergy (μ : Measure Y) u ≠ (⊤ : ℝ≥0∞) →
          (∫ x in Metric.ball z r,
            (u x - (∫ y in Metric.ball z r, u y ∂(μ : Measure Y)) /
              (μ (Metric.ball z r) : ℝ)) ^ 2 ∂(μ : Measure Y)) ≤
            (16 * r ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
              Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r)))) *
              (cheegerEnergy (μ : Measure Y) u).toReal := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  obtain ⟨ι, hι, Y, mY, pY, hex⟩ :=
    exists_normalized_riemannian_exhaustion_with_comparison_family M g hg o hq R hR hmono
      hRtop hRic (∅ : Set ℝ) (by simp) (by simp)
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨z, ν, νR, F, δ, ε, hloc, hs, hu, hνR, hFm, hbase, hδ, hδlim,
    hFb, hdist, hdense, _, _, hweak, hsmall, hsphere, _⟩ := hex
  refine ⟨ι, hι, Y, mY, pY, z, ν, νR, F, δ, hloc, hs, hu, hνR, hFm, hbase,
    hδ, hδlim, hFb, hdist, hdense, hweak, ?_⟩
  intro m r hr hrR
  let σ (i : ℕ) : FiniteMeasure (riemannianClosedBallOf (g (ι i)) (o (ι i)) (3 * r)) :=
    (riemannianVolumeMeasure I (M (ι i)) (g (ι i))
      (riemannianBallOf (g (ι i)) (o (ι i)) (3 * r)) /
      riemannianVolumeMeasure I (M (ι i)) (g (ι i))
        (riemannianBallOf (g (ι i)) (o (ι i)) 1)).toNNReal •
      (riemannianBallProbability (g (ι i)) (hg (ι i)) (o (ι i)) (3 * r)
        (by positivity)).toFiniteMeasure
  let G (i : ℕ) := F m i ∘ Set.inclusion (show
    riemannianClosedBallOf (g (ι i)) (o (ι i)) (3 * r) ⊆
      riemannianClosedBallOf (g (ι i)) (o (ι i)) (R m) from
      fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hrR.le))
  let μ := (νR m).restrict (Metric.ball z (3 * r))
  have hG (i : ℕ) : Measurable (G i) := (hFm m i).comp (measurable_inclusion _)
  have hσ : Tendsto (fun i => (σ i).map (G i)) atTop (𝓝 μ) := by
    convert hsmall m (3 * r) (by positivity) hrR using 1
    funext i
    rw [show σ i = _ from rfl, FiniteMeasure.map_smul _ (hG i).aemeasurable]
    rfl
  have hμeq : (μ : Measure Y) = ν.restrict (Metric.ball z (3 * r)) := by
    rw [show (μ : Measure Y) = (νR m : Measure Y).restrict (Metric.ball z (3 * r)) from rfl,
      hνR m, Measure.restrict_restrict_of_subset (Metric.ball_subset_ball hrR.le)]
  have hpos : μ (Metric.ball z r) ≠ 0 := by
    have hBall : (μ (Metric.ball z r) : ℝ≥0∞) = ν (Metric.ball z r) := by
      rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hμeq,
        Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        inter_eq_left.mpr (Metric.ball_subset_ball (by linarith : r ≤ 3 * r))]
    have hνpos := (Measure.mem_support_iff_forall z).mp
      (show z ∈ ν.support by rw [hs]; trivial) (Metric.ball z r) (Metric.ball_mem_nhds z hr)
    intro hh
    rw [hh, ENNReal.coe_zero] at hBall
    exact hνpos.ne' hBall.symm
  have hsμ : (μ : Measure Y) (Metric.sphere z r) = 0 := by
    rw [hμeq]
    exact Measure.absolutelyContinuous_restrict (hsphere z r hr)
  have hcarry : ∀ᵐ y ∂(μ : Measure Y), y ∈ Metric.ball z (3 * r) := by
    rw [hμeq]
    exact ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hdlim : Tendsto (fun i => 2 * δ m i) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hδlim m).const_mul 2
  exact cheeger_poincare_of_riemannian_observations
    (fun i => M (ι i)) (fun i => g (ι i)) (fun i => hg (ι i)) hn hq
    (fun i => hRic (ι i)) (fun i => o (ι i)) z hr hrR
    (fun i => 2 * δ m i) (fun i => mul_nonneg (by norm_num) (hδ m i).le)
    hdlim (F m) (hbase m) (hdist m) (hdense m) (hFm m) μ hσ hcarry hsμ hpos

end RicciFlow.Analysis.Estimates
