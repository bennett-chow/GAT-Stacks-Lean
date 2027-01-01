/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.SlopeRecoveryFamily
import RicciFlow.Analysis.Estimates.ObservedGradientEnergy
import RicciFlow.MeasureTheory.Integral.ScalarUniformApproximation

/-! Measured recovery under a fixed continuous slope majorant. Actual compact
Lipschitz source functions preserve scalar L2 approximation through the original
maps. Absolute continuity of the finite observations supplies gradient
integrability, and weak measure convergence gives the energy limsup bound. -/

noncomputable section
open Set Metric Filter Bundle Manifold MeasureTheory
open scoped NNReal ENNReal Topology Manifold ContDiff BoundedContinuousFunction
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Actual local slope recovery gives strong scalar L2 approximation and an
energy upper bound through the same weakly convergent finite observations. -/
theorem exists_measured_recovery_of_slope_majorant
    (M : ℕ → Type*) [∀ n, MetricSpace (M n)] [∀ n, ProperSpace (M n)]
    [∀ n, ChartedSpace H (M n)] [∀ n, IsManifold I ∞ (M n)]
    (g : ∀ n, SmoothRiemannianMetric I (M n))
    (hmetric : ∀ n (x y : M n), edist x y = riemannianEDistOf (g n) x y)
    (o : ∀ n, M n) {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (z : Y)
    {t b B R : ℝ} (hR : 0 < R) (htb : t < b) (hbB : b < B) (hBR : B < R)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (F : ∀ n, Metric.closedBall (o n) R → Y)
    (hbase : ∀ n, F n ⟨o n, mem_closedBall_self hR.le⟩ = z)
    (hdist : ∀ n (x y : Metric.closedBall (o n) R),
      |dist (F n x) (F n y) - dist (x : M n) y| ≤ δ n)
    (hdense : ∀ n y, y ∈ Metric.ball z R → ∃ x, dist (F n x) y ≤ δ n)
    (φ : Y →ᵇ ℝ) {L : ℝ≥0} (hφ : LipschitzWith L φ)
    (hsupp : tsupport φ ⊆ Metric.closedBall z t)
    (A : Y →ᵇ ℝ) (hmajor : ∀ y, (asymptoticLipschitz φ y).toReal ≤ A y)
    {η : ℝ} (hη : 0 < η) :
    let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
    let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
    ∀ (σ : ∀ n, FiniteMeasure (Metric.closedBall (o n) R)),
    (∀ n, (σ n : Measure (Metric.closedBall (o n) R)).map Subtype.val ≪
      riemannianVolumeMeasure I (M n) (g n)) →
    (∀ n, Measurable (F n)) → ∀ (ν : FiniteMeasure Y),
    Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 ν) →
    ∃ (K : ℝ≥0) (u : ∀ n, M n → ℝ),
      (∀ n, LipschitzWith K (u n)) ∧ (∀ n, HasCompactSupport (u n)) ∧
      (∀ n, tsupport (u n) ⊆ Metric.ball (o n) R) ∧
      (∀ n x, |u n x| ≤ ‖φ‖) ∧
      (∀ n, Integrable (fun x : Metric.closedBall (o n) R => (u n x - φ (F n x)) ^ 2)
        (σ n : Measure (Metric.closedBall (o n) R))) ∧
      Tendsto (fun n => ∫ x : Metric.closedBall (o n) R, (u n x - φ (F n x)) ^ 2
        ∂(σ n : Measure (Metric.closedBall (o n) R))) atTop (𝓝 0) ∧
      (∀ n, Integrable (fun x : Metric.closedBall (o n) R => u n x ^ 2)
        (σ n : Measure (Metric.closedBall (o n) R))) ∧
      Tendsto (fun n => ∫ x : Metric.closedBall (o n) R, u n x ^ 2
        ∂(σ n : Measure (Metric.closedBall (o n) R))) atTop
          (𝓝 (∫ y, φ y ^ 2 ∂(ν : Measure Y))) ∧
      (∀ n, Integrable (fun x : Metric.closedBall (o n) R => normGradSqFun (g n) (u n) x)
        (σ n : Measure (Metric.closedBall (o n) R))) ∧
      ∀ ε > 0, ∀ᶠ n in atTop,
        (∫ x : Metric.closedBall (o n) R, normGradSqFun (g n) (u n) x
          ∂(σ n : Measure (Metric.closedBall (o n) R))) ≤
            (∫ y, (A y + η) ^ 2 ∂(ν : Measure Y)) + ε := by
  classical
  let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
  let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
  dsimp only
  intro σ hσ hFm ν hweak
  obtain ⟨K, κ, hκ, u, hu, hc, hs, hb, he, hg⟩ :=
    exists_compact_recovery_family_of_slope_majorant M g hmetric o z hR htb hbB hBR
      δ hδ hδlim F hbase hdist hdense φ hφ hsupp A hmajor hη
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp he
  let e : ℕ → ℝ := fun n => if N ≤ n then (L : ℝ) * δ n else 2 * ‖φ‖
  have helim : Tendsto e atTop (𝓝 0) := by
    have ht : Tendsto (fun n => (L : ℝ) * δ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hδlim
    apply ht.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [e, ite_eq_left hn]
  have herr (n : ℕ) (x : Metric.closedBall (o n) R) : |u n x - φ (F n x)| ≤ e n := by
    by_cases hn : N ≤ n
    · simpa only [e, ite_eq_left hn] using hN n hn x
    · calc
        _ ≤ |u n x| + |φ (F n x)| := abs_sub _ _
        _ ≤ ‖φ‖ + ‖φ‖ := add_le_add (hb n x) (φ.norm_coe_le_norm _)
        _ = e n := by simp only [e, ite_eq_right hn]; ring
  have hum (n : ℕ) : AEStronglyMeasurable (fun x : Metric.closedBall (o n) R => u n x)
      (σ n : Measure (Metric.closedBall (o n) R)) :=
    ((hu n).continuous.measurable.comp measurable_subtype_coe).aestronglyMeasurable
  obtain ⟨herrorInt, herrorLim⟩ :=
    FiniteMeasure.tendsto_integral_sq_error_of_tendsto_map_of_uniform_error σ F hFm hweak φ
      (fun n x => u n x) hum helim (fun n => Eventually.of_forall (herr n))
  obtain ⟨hsquareInt, hsquareLim⟩ :=
    FiniteMeasure.tendsto_integral_square_of_tendsto_map_of_uniform_error σ F hFm hweak φ
      (fun n x => u n x) hum helim (fun n => Eventually.of_forall (herr n))
  let Aη : Y →ᵇ ℝ := A + BoundedContinuousFunction.const Y η
  let v (n : ℕ) (x : Metric.closedBall (o n) R) : ℝ := A (F n x) + η + κ * δ n
  have hvm (n : ℕ) : AEStronglyMeasurable (v n)
      (σ n : Measure (Metric.closedBall (o n) R)) :=
    (((A.continuous.measurable.comp (hFm n)).add_const η).add_const (κ * δ n)).aestronglyMeasurable
  have hκlim : Tendsto (fun n => κ * δ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hδlim
  have hve (n : ℕ) (x : Metric.closedBall (o n) R) : |v n x - Aη (F n x)| ≤ κ * δ n := by
    change |(A (F n x) + η + κ * δ n) - (A (F n x) + η)| ≤ κ * δ n
    rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg hκ (hδ n))]
  obtain ⟨hvInt, hvLim⟩ :=
    FiniteMeasure.tendsto_integral_square_of_tendsto_map_of_uniform_error σ F hFm hweak Aη
      v hvm hκlim (fun n => Eventually.of_forall (hve n))
  have henergyInt (n : ℕ) := integrable_normGradSq_on_observation
    (g n) (hmetric n) (σ n : Measure (Metric.closedBall (o n) R)) (hσ n) (hu n)
  have henergyBound (n : ℕ) := integral_normGradSq_le_observation_majorant
    (g n) (hmetric n) (σ n : Measure (Metric.closedBall (o n) R)) (hσ n) (hu n)
    (v n) (hvInt n) (hg n)
  refine ⟨K, u, hu, hc, hs, hb, herrorInt, herrorLim, hsquareInt, hsquareLim, henergyInt, ?_⟩
  intro ε hε
  filter_upwards [hvLim.eventually (gt_mem_nhds (lt_add_of_pos_right
    (∫ y, Aη y ^ 2 ∂(ν : Measure Y)) hε))] with n hn
  exact (henergyBound n).trans hn.le

end RicciFlow.Analysis.Estimates
