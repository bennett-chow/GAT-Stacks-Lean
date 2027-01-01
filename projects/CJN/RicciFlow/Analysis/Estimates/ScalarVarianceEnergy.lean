/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.LocalPoincareObservation
import RicciFlow.Analysis.Estimates.LocalVarianceConvergence
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness

/-! Actual strong scalar convergence transfers local Poincare variance to a lower
bound for the original source gradient energies. This does not assert the full
varying-space Cheeger-energy lower bound. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal ProbabilityTheory

namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
open Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
open scoped BoundedContinuousFunction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The variance of an actual strong scalar limit gives a quantitative lower
bound for the original source gradient energies on the threefold observation.
Only the limiting inner sphere must be null; no source sphere-nullness or
varying-space Cheeger-energy lower bound is assumed. -/
theorem scalar_variance_div_poincare_le_liminf_source_energy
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
    (ν : Measure Y) (Metric.sphere z r) = 0 → ν (Metric.ball z r) ≠ 0 →
    ∀ (u : Y → ℝ), Measurable u → MemLp u 2 (ν : Measure Y) →
    (∀ ψ : Y →ᵇ ℝ, Tendsto
      (fun n => ∫ x : riemannianClosedBallOf (g n) (o n) (3 * r),
        f n x * ψ (F n x) ∂(σ n : Measure _)) atTop
      (𝓝 (∫ y, u y * ψ y ∂(ν : Measure Y)))) →
    Tendsto (fun n => ∫ x : riemannianClosedBallOf (g n) (o n) (3 * r),
      f n x ^ 2 ∂(σ n : Measure _)) atTop (𝓝 (∫ y, u y ^ 2 ∂(ν : Measure Y))) →
    ENNReal.ofReal
      ((∫ y in Metric.ball z r,
        (u y - (∫ x in Metric.ball z r, u x ∂(ν : Measure Y)) /
          (ν (Metric.ball z r) : ℝ)) ^ 2 ∂(ν : Measure Y)) /
        (8 * r ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
          Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))))) ≤
      Filter.liminf (fun n => ENNReal.ofReal
        (∫ x : riemannianClosedBallOf (g n) (o n) (3 * r), normGradSqFun (g n) (f n) x
          ∂(σ n : Measure _))) atTop := by
  let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
  let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
  let : Nonempty Y := ⟨z⟩
  dsimp only
  intro hFm ν hweak hs hpos u hum hu hpair hnorm
  let σ (n : ℕ) : FiniteMeasure (riemannianClosedBallOf (g n) (o n) (3 * r)) :=
    (riemannianVolumeMeasure I (M n) (g n) (riemannianBallOf (g n) (o n) (3 * r)) /
      riemannianVolumeMeasure I (M n) (g n) (riemannianBallOf (g n) (o n) 1)).toNNReal •
      (riemannianBallProbability (g n) (hg n) (o n) (3 * r) (by positivity)).toFiniteMeasure
  let S (n : ℕ) := {x : riemannianClosedBallOf (g n) (o n) (3 * r) |
    (x : M n) ∈ riemannianBallOf (g n) (o n) r}
  let d (n : ℕ) (x : riemannianClosedBallOf (g n) (o n) (3 * r)) :=
    (riemannianEDistOf (g n) (o n) x).toReal
  have hdm (n : ℕ) : Measurable (d n) :=
    (continuous_riemannianEDist (g n) (o n)).measurable.ennreal_toReal.comp measurable_subtype_coe
  have hd (n : ℕ) (x : riemannianClosedBallOf (g n) (o n) (3 * r)) :
      |d n x - dist (F n x) z| ≤ δ n := by
    have hh := hdist n ⟨o n, by
      change riemannianEDistOf (g n) (o n) (o n) ≤ ENNReal.ofReal (3 * r)
      rw [riemannianEDistOf_self]; exact bot_le⟩ x
    simpa only [hbase, dist_comm z, abs_sub_comm, d] using hh
  have hset (n : ℕ) : {x | d n x < r} = S n := by
    ext x
    change (riemannianEDistOf (g n) (o n) x).toReal < r ↔
      riemannianEDistOf (g n) (o n) x < ENNReal.ofReal r
    rw [← ENNReal.ofReal_lt_ofReal_iff hr,
      ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (g n) (o n) x)]
  have hfc (n : ℕ) : Continuous
      (fun x : riemannianClosedBallOf (g n) (o n) (3 * r) => f n x) :=
    (hf n).continuousOn.comp_continuous continuous_subtype_val fun x =>
      x.property.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < ρ) |>.mpr h3rρ)
  have hfm (n : ℕ) := (hfc n).measurable
  have hfmem (n : ℕ) : MemLp
      (fun x : riemannianClosedBallOf (g n) (o n) (3 * r) => f n x) 2 (σ n : Measure _) := by
    let : CompactSpace (riemannianClosedBallOf (g n) (o n) (3 * r)) :=
      isCompact_iff_compactSpace.mp ((hg n).closedEBall_isCompact (o n) (3 * r))
    exact (hfc n).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hvar := tendsto_variance_on_distance_sublevel σ F hFm ν hweak
    (fun n x => f n x) u hfm hum hfmem hu hpair hnorm z d hdm δ hδ hd r hs hpos
  simp only [hset] at hvar
  let P := 8 * r ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
    Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r)))
  have hP : 0 < P := by dsimp only [P]; positivity
  have hsource (n : ℕ) :
      (∫ x in S n, (f n x - (∫ y in S n, f n y ∂(σ n : Measure _)) /
        (σ n (S n) : ℝ)) ^ 2 ∂(σ n : Measure _)) ≤
      P * ∫ x : riemannianClosedBallOf (g n) (o n) (3 * r), normGradSqFun (g n) (f n) x
        ∂(σ n : Measure _) :=
    local_unit_weighted_ball_variance_le_gradient_energy (g n) (hg n) hn (o n) hq hr
      (fun x _ v => hRic n x v) h3rρ (hf n)
  have hlim := ENNReal.tendsto_ofReal (hvar.div_const P)
  rw [← hlim.liminf_eq]
  refine Filter.liminf_le_liminf (Eventually.of_forall fun n => ?_)
  apply ENNReal.ofReal_le_ofReal
  exact (div_le_iff₀ hP).mpr ((hsource n).trans_eq (mul_comm _ _))

end RicciFlow.Analysis.Estimates
