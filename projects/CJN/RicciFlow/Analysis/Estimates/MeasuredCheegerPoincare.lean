/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.RiemannianPoincareObservation
import RicciFlow.Analysis.Estimates.LocalVarianceConvergence
import RicciFlow.Analysis.Estimates.RiemannianCheegerRecovery
import RicciFlow.Analysis.Estimates.ScalarGraphTesting

/-! Local Poincare for finite Cheeger-energy classes on actual measured
Riemannian observations. Smooth finite-energy recovery and localization of
scalar moments pass the source gradient estimate to the limit. The smaller
variance ball and threefold energy observation are distinct, and the larger
support buffer remains explicit. This does not prove the varying-space energy
lower bound or singular quadraticity. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal ProbabilityTheory BoundedContinuousFunction

namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
open Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The actual measured Riemannian observations inherit a local Poincare
inequality for every finite Cheeger-energy class. The variance is measured on
the inner ball and the relaxed energy on its threefold observation buffer. -/
theorem cheeger_poincare_of_riemannian_observations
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
    {r R : ℝ} (hr : 0 < r) (hrR : 3 * r < R)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (F : ∀ n, riemannianClosedBallOf (g n) (o n) R → Y)
    (hbase : ∀ n, F n ⟨o n, by
      change riemannianEDistOf (g n) (o n) (o n) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩ = z)
    (hdist : ∀ n (x y : riemannianClosedBallOf (g n) (o n) R),
      |dist (F n x) (F n y) - (riemannianEDistOf (g n) (x : M n) y).toReal| ≤ δ n)
    (hdense : ∀ n y, y ∈ Metric.ball z R → ∃ x, dist (F n x) y ≤ δ n) :
    let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
    let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
    let σ (n : ℕ) : FiniteMeasure (riemannianClosedBallOf (g n) (o n) (3 * r)) :=
      (riemannianVolumeMeasure I (M n) (g n) (riemannianBallOf (g n) (o n) (3 * r)) /
        riemannianVolumeMeasure I (M n) (g n) (riemannianBallOf (g n) (o n) 1)).toNNReal •
        (riemannianBallProbability (g n) (hg n) (o n) (3 * r) (by positivity)).toFiniteMeasure
    let G (n : ℕ) := F n ∘ Set.inclusion (show
      riemannianClosedBallOf (g n) (o n) (3 * r) ⊆ riemannianClosedBallOf (g n) (o n) R from
      fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hrR.le))
    (∀ n, Measurable (F n)) → ∀ (ν : FiniteMeasure Y),
    Tendsto (fun n => (σ n).map (G n)) atTop (𝓝 ν) →
    (∀ᵐ y ∂(ν : Measure Y), y ∈ Metric.ball z (3 * r)) →
    (ν : Measure Y) (Metric.sphere z r) = 0 → ν (Metric.ball z r) ≠ 0 →
    ∀ u : Lp ℝ 2 (ν : Measure Y), cheegerEnergy (ν : Measure Y) u ≠ (⊤ : ℝ≥0∞) →
    (∫ x in Metric.ball z r,
      (u x - (∫ y in Metric.ball z r, u y ∂(ν : Measure Y)) / (ν (Metric.ball z r) : ℝ)) ^ 2
        ∂(ν : Measure Y)) ≤
      (16 * r ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r)))) *
        (cheegerEnergy (ν : Measure Y) u).toReal := by
  let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
  let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
  let : Nonempty Y := ⟨z⟩
  dsimp only
  intro hFm ν hweak hcarry hs hpos u hu
  have hν : ν ≠ 0 := by intro h; apply hpos; rw [h]; rfl
  let σ (n : ℕ) : FiniteMeasure (riemannianClosedBallOf (g n) (o n) (3 * r)) :=
    (riemannianVolumeMeasure I (M n) (g n) (riemannianBallOf (g n) (o n) (3 * r)) /
      riemannianVolumeMeasure I (M n) (g n) (riemannianBallOf (g n) (o n) 1)).toNNReal •
      (riemannianBallProbability (g n) (hg n) (o n) (3 * r) (by positivity)).toFiniteMeasure
  let G (n : ℕ) := F n ∘ Set.inclusion (show
    riemannianClosedBallOf (g n) (o n) (3 * r) ⊆ riemannianClosedBallOf (g n) (o n) R from
      fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hrR.le))
  have hGm (n : ℕ) : Measurable (G n) := (hFm n).comp (measurable_inclusion _)
  obtain ⟨v, hvm, huv, w, hw, hwc, _, hwi, hnorm, hEi, hElim, hgraph⟩ :=
    exists_riemannian_smooth_cheegerEnergy_recovery M g hg o z (by positivity : 0 < 3 * r)
      hrR δ hδ hδlim F hbase hdist hdense hFm ν hν hweak hcarry u hu
  have hv : MemLp v 2 (ν : Measure Y) := (Lp.memLp u).ae_eq huv
  have hnrm : ‖u‖ ^ 2 = ∫ y, v y ^ 2 ∂(ν : Measure Y) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [huv] with y hy
    rw [hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hwm (n : ℕ) :
      Measurable (fun x : riemannianClosedBallOf (g n) (o n) (3 * r) => w n x) :=
    (hw n).continuous.measurable.comp measurable_subtype_coe
  have hwMem (n : ℕ) : MemLp (fun x : riemannianClosedBallOf (g n) (o n) (3 * r) => w n x)
      2 (σ n : Measure _) :=
    (memLp_two_iff_integrable_sq (hwm n).aestronglyMeasurable).mpr (hwi n)
  obtain ⟨K, hK⟩ := (Metric.isBounded_range_of_tendsto _ hnorm).bddAbove
  have hpair := tendsto_scalar_testing_of_graph_and_L2_bound σ G hGm
    (fun n x => w n x) hwm hwMem ν v hvm hv hgraph (fun n => hK (mem_range_self n))
  let d (n : ℕ) (x : riemannianClosedBallOf (g n) (o n) (3 * r)) :=
    (riemannianEDistOf (g n) (o n) x).toReal
  have hdm (n : ℕ) : Measurable (d n) :=
    (continuous_riemannianEDist (g n) (o n)).measurable.ennreal_toReal.comp measurable_subtype_coe
  have hd (n : ℕ) (x : riemannianClosedBallOf (g n) (o n) (3 * r)) :
      |d n x - dist (G n x) z| ≤ δ n := by
    have hh := hdist n
      ⟨x, x.property.trans (ENNReal.ofReal_le_ofReal hrR.le)⟩
      ⟨o n, by
        change riemannianEDistOf (g n) (o n) (o n) ≤ ENNReal.ofReal R
        rw [riemannianEDistOf_self]; exact bot_le⟩
    rw [hbase n, riemannianEDistOf_comm (g n) (x : M n) (o n), abs_sub_comm] at hh
    exact hh
  let S (n : ℕ) := {x : riemannianClosedBallOf (g n) (o n) (3 * r) |
    (x : M n) ∈ riemannianBallOf (g n) (o n) r}
  have hS (n : ℕ) : {x | d n x < r} = S n := by
    ext x
    exact (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top (g n) (o n) x)).symm
  have hvar := tendsto_variance_on_distance_sublevel σ G hGm ν hweak
    (fun n x => w n x) v hwm hvm hwMem hv hpair
    (by simpa only [hnrm] using hnorm) z d hdm δ hδlim hd r hs hpos
  simp only [hS] at hvar
  let C := 8 * r ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
    Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r)))
  have hC : 0 < C := by dsimp only [C]; positivity
  have hbound (n : ℕ) :
      (∫ x in S n, (w n x - (∫ y in S n, w n y ∂(σ n : Measure _)) /
        (σ n (S n) : ℝ)) ^ 2 ∂(σ n : Measure _)) ≤
      C * ∫ x : riemannianClosedBallOf (g n) (o n) (3 * r),
        normGradSqFun (g n) (w n) x ∂(σ n : Measure _) :=
    unit_weighted_ball_variance_le_gradient_energy (g n) (hg n) hn (o n) hq hr
      (fun x _ v => hRic n x v) (hw n) (hwc n)
  have hlimit : (∫ x in Metric.ball z r,
      (v x - (∫ y in Metric.ball z r, v y ∂(ν : Measure Y)) /
        (ν (Metric.ball z r) : ℝ)) ^ 2 ∂(ν : Measure Y)) ≤
      C * (2 * (cheegerEnergy (ν : Measure Y) u).toReal) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    apply le_of_tendsto hvar
    filter_upwards [hElim (ε / C) (div_pos hε hC)] with n hnE
    have hh := (hbound n).trans (mul_le_mul_of_nonneg_left hnE hC.le)
    have heq : C * (2 * (cheegerEnergy (ν : Measure Y) u).toReal + ε / C) =
        C * (2 * (cheegerEnergy (ν : Measure Y) u).toReal) + ε := by
      field_simp
    exact hh.trans_eq heq
  have hmeanEq : (∫ y in Metric.ball z r, u y ∂(ν : Measure Y)) =
      ∫ y in Metric.ball z r, v y ∂(ν : Measure Y) :=
    integral_congr_ae (ae_restrict_of_ae huv)
  have hvarEq : (∫ x in Metric.ball z r,
      (u x - (∫ y in Metric.ball z r, u y ∂(ν : Measure Y)) /
        (ν (Metric.ball z r) : ℝ)) ^ 2 ∂(ν : Measure Y)) =
      ∫ x in Metric.ball z r,
        (v x - (∫ y in Metric.ball z r, v y ∂(ν : Measure Y)) /
          (ν (Metric.ball z r) : ℝ)) ^ 2 ∂(ν : Measure Y) := by
    rw [hmeanEq]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae huv] with x hx
    rw [hx]
  rw [hvarEq]
  convert hlimit using 1
  dsimp only [C]
  ring

end RicciFlow.Analysis.Estimates
