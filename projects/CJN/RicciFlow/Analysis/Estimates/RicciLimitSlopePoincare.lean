/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.RicciLimitCheegerPoincare
import RicciFlow.Analysis.Sobolev.RelaxedSlopeOpenRestriction

/-! Local Poincare on the actual normalized Ricci limit, written using the
global canonical minimal relaxed slope. Exact open restriction converts the
threefold observation energy to half the global slope integral there. The
estimate remains centered at the chosen exhaustion basepoint; no arbitrary-
center gradient estimate or varying-space energy lower bound is asserted. -/

noncomputable section
open Bundle Manifold Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal ProbabilityTheory BoundedContinuousFunction
namespace RicciFlow.Analysis.Estimates

private theorem variance_le_slope_integral_of_restricted_poincare
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) (ν : FiniteMeasure Y) {S U : Set Y}
    (hS : MeasurableSet S) (hU : IsOpen U) (hSU : S ⊆ U)
    (hν : (ν : Measure Y) = μ.restrict U) (A : ℝ)
    (hP : ∀ v : Lp ℝ 2 (ν : Measure Y), cheegerEnergy (ν : Measure Y) v ≠ ⊤ →
      (∫ x in S, (v x - (∫ y in S, v y ∂(ν : Measure Y)) / (ν S : ℝ)) ^ 2
        ∂(ν : Measure Y)) ≤ A * (cheegerEnergy (ν : Measure Y) v).toReal)
    (u : Lp ℝ 2 μ) (hu : cheegerEnergy μ u ≠ ⊤) :
    (∫ x in S, (u x - (∫ y in S, u y ∂μ) / (μ S).toReal) ^ 2 ∂μ) ≤
      (A / 2) * ∫ x in U, minimalRelaxedSlope u hu x ^ 2 ∂μ := by
  have hmass : (ν S : ℝ) = (μ S).toReal := by
    rw [← ENNReal.coe_toReal (ν S), FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      hν, Measure.restrict_apply hS, inter_eq_left.mpr hSU]
  have hP' : ∀ v : Lp ℝ 2 (μ.restrict U), cheegerEnergy (μ.restrict U) v ≠ ⊤ →
      (∫ x in S, (v x - (∫ y in S, v y ∂(μ.restrict U)) / (μ S).toReal) ^ 2
        ∂(μ.restrict U)) ≤ A * (cheegerEnergy (μ.restrict U) v).toReal := by
    rw [← hν]
    simpa only [hmass] using hP
  let v := Lp.restrictL2 μ U u
  have hv : cheegerEnergy (μ.restrict U) v ≠ ⊤ := cheegerEnergy_restrict_ne_top u hu U
  have hp := hP' v hv
  have hae : (v : Y → ℝ) =ᵐ[μ.restrict S] u :=
    ae_restrict_of_ae_restrict_of_subset hSU (Lp.coeFn_restrictL2 μ U u)
  have hmean : (∫ y in S, v y ∂(μ.restrict U)) = ∫ y in S, u y ∂μ := by
    rw [Measure.restrict_restrict_of_subset hSU]
    exact integral_congr_ae hae
  have hvar : (∫ x in S, (v x - (∫ y in S, v y ∂(μ.restrict U)) / (μ S).toReal) ^ 2
      ∂(μ.restrict U)) =
      ∫ x in S, (u x - (∫ y in S, u y ∂μ) / (μ S).toReal) ^ 2 ∂μ := by
    rw [hmean, Measure.restrict_restrict_of_subset hSU]
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    rw [hx]
  rw [hvar, show cheegerEnergy (μ.restrict U) v = _ from
    cheegerEnergy_open_restrict_eq u hu hU, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg _)] at hp
  simpa only [div_eq_mul_inv, mul_assoc] using hp

open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
open Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Every globally finite-energy scalar on the actual normalized Ricci limit
satisfies the basepoint-centered Poincare estimate with the global canonical
slope integrated over the threefold ball. -/
theorem exists_riemannian_exhaustion_with_slopePoincare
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
          ∀ (u : Lp ℝ 2 ν) (hu : cheegerEnergy ν u ≠ (⊤ : ℝ≥0∞)),
          (∫ x in Metric.ball z r,
            (u x - (∫ y in Metric.ball z r, u y ∂ν) / (ν (Metric.ball z r)).toReal) ^ 2 ∂ν) ≤
            (8 * r ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
              Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r)))) *
              ∫ x in Metric.ball z (3 * r), minimalRelaxedSlope u hu x ^ 2 ∂ν := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  obtain ⟨ι, hι, Y, mY, pY, hex⟩ := exists_riemannian_exhaustion_with_cheegerPoincare
    M g hg o hn hq R hR hmono hRtop hRic
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨z, ν, νR, F, δ, hloc, hs, hunit, hνR, hFm, hbase, hδ, hδlim,
    hFb, hdist, hdense, hweak, hP⟩ := hex
  let : Nonempty Y := ⟨z⟩
  refine ⟨ι, hι, Y, mY, pY, z, ν, νR, F, δ, hloc, hs, hunit, hνR, hFm, hbase,
    hδ, hδlim, hFb, hdist, hdense, hweak, ?_⟩
  intro m r hr hrR u hu
  let μ := (νR m).restrict (Metric.ball z (3 * r))
  have hμeq : (μ : Measure Y) = ν.restrict (Metric.ball z (3 * r)) := by
    rw [show (μ : Measure Y) = (νR m : Measure Y).restrict (Metric.ball z (3 * r)) from rfl,
      hνR m, Measure.restrict_restrict_of_subset (Metric.ball_subset_ball hrR.le)]
  have hp := variance_le_slope_integral_of_restricted_poincare ν μ
    Metric.isOpen_ball.measurableSet Metric.isOpen_ball
    (Metric.ball_subset_ball (by linarith : r ≤ 3 * r)) hμeq
    (16 * r ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
      Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r)))) (hP m r hr hrR) u hu
  calc
    _ ≤ _ := hp
    _ = _ := by ring

end RicciFlow.Analysis.Estimates
