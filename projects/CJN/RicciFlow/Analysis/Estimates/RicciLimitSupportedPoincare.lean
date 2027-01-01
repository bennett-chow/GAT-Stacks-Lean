/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.RicciLimitSlopePoincare
import RicciFlow.Analysis.Estimates.SupportedPoincare

/-! Dirichlet Poincare coercivity on the actual normalized Ricci-limit exhaustion.
The full scalar L2 norm is bounded by the actual canonical slope energy. The
positive measure of a zero annulus is retained as the geometric nondegeneracy
condition; no singular quadraticity is asserted. -/

noncomputable section
open Bundle Manifold Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal ProbabilityTheory BoundedContinuousFunction
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
open Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- On the actual Ricci-limit exhaustion, a finite-energy scalar supported in
an inner closed ball has its full L2 norm controlled by the canonical slope on
the threefold observation. The positive measure of the zero annulus is explicit. -/
theorem exists_riemannian_exhaustion_with_supported_slopePoincare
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
          ∀ (a : ℝ), a < r →
          ∀ (u : Lp ℝ 2 ν) (hu : cheegerEnergy ν u ≠ (⊤ : ℝ≥0∞)),
          (∀ᵐ y ∂ν, y ∉ Metric.closedBall z a → u y = 0) →
          0 < (ν (Metric.ball z r \ Metric.closedBall z a)).toReal →
          ‖u‖ ^ 2 ≤
            (2 * (1 + (ν (Metric.ball z r)).toReal /
              (ν (Metric.ball z r \ Metric.closedBall z a)).toReal)) *
            (8 * r ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
              Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r)))) *
              ∫ x in Metric.ball z (3 * r), minimalRelaxedSlope u hu x ^ 2 ∂ν := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  obtain ⟨ι, hι, Y, mY, pY, hex⟩ := exists_riemannian_exhaustion_with_slopePoincare
    M g hg o hn hq R hR hmono hRtop hRic
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨z, ν, νR, F, δ, hloc, hs, hunit, hνR, hFm, hbase, hδ, hδlim,
    hFb, hdist, hdense, hweak, hP⟩ := hex
  let : IsLocallyFiniteMeasure ν := hloc
  refine ⟨ι, hι, Y, mY, pY, z, ν, νR, F, δ, hloc, hs, hunit, hνR, hFm, hbase,
    hδ, hδlim, hFb, hdist, hdense, hweak, ?_⟩
  intro m r hr hrR a har u hu hsupp hgap
  let : IsFiniteMeasure (ν.restrict (Metric.ball z r)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall z r).measure_lt_top⟩
  have hz : (u : Y → ℝ) =ᵐ[ν.restrict (Metric.ball z r \ Metric.closedBall z a)] 0 := by
    filter_upwards [ae_restrict_of_ae hsupp,
      ae_restrict_mem
        (Metric.isOpen_ball.measurableSet.diff Metric.isClosed_closedBall.measurableSet)]
      with y hy hmem
    exact hy hmem.2
  have hh := integral_sq_le_variance_of_ae_zero_on_subset
    (μ := ν) sdiff_subset hgap ((Lp.memLp u).mono_measure Measure.restrict_le_self) hz
  have hint : (∫ x in Metric.ball z r, u x ^ 2 ∂ν) = ∫ x, u x ^ 2 ∂ν := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hsupp] with y hy hnot
    rw [hy (fun hA => hnot (Metric.closedBall_subset_ball har hA)), zero_pow (by decide : 2 ≠ 0)]
  have hnorm : ‖u‖ ^ 2 = ∫ x, u x ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [hint, ← hnorm] at hh
  refine hh.trans ?_
  calc
    _ ≤ (2 * (1 + (ν (Metric.ball z r)).toReal /
          (ν (Metric.ball z r \ Metric.closedBall z a)).toReal)) *
        ((8 * r ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
          Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r)))) *
          ∫ x in Metric.ball z (3 * r), minimalRelaxedSlope u hu x ^ 2 ∂ν) :=
      mul_le_mul_of_nonneg_left (hP m r hr hrR u hu) (by positivity)
    _ = _ := by ring

end RicciFlow.Analysis.Estimates
