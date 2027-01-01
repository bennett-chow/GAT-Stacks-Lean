/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.SlopeEnergyRecovery
import RicciFlow.Analysis.Estimates.SmoothObservationApproximation
import RicciFlow.MeasureTheory.Integral.ScalarL2Approximation

/-! Smooth compact recovery of Lipschitz limit tests on the original measured
volume observations. Local patch recovery controls the actual asymptotic-slope
energy, and support-preserving smoothing retains its limsup bound. The scalar
L2 error and squared norms converge through the same maps. No varying-space
energy lower bound or singular weak-gradient identification is asserted. -/

noncomputable section
open Set Metric Filter Bundle Manifold MeasureTheory
open scoped NNReal ENNReal Topology Manifold ContDiff BoundedContinuousFunction
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure

private theorem tendsto_integral_sq_of_sq_error
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ : ∀ n, Measure (X n)) (f g : ∀ n, X n → ℝ)
    (hf : ∀ n, MemLp (f n) 2 (μ n)) (hg : ∀ n, MemLp (g n) 2 (μ n))
    (herr : Tendsto (fun n => ∫ x, (f n x - g n x) ^ 2 ∂μ n) atTop (𝓝 0))
    {a : ℝ} (hgg : Tendsto (fun n => ∫ x, g n x ^ 2 ∂μ n) atTop (𝓝 a)) :
    Tendsto (fun n => ∫ x, f n x ^ 2 ∂μ n) atTop (𝓝 a) := by
  have hpair : Tendsto (fun n => ∫ x, (f n x - g n x) * g n x ∂μ n) atTop (𝓝 0) := by
    have hbound (n : ℕ) : ‖∫ x, (f n x - g n x) * g n x ∂μ n‖ ≤
        Real.sqrt (∫ x, (f n x - g n x) ^ 2 ∂μ n) *
          Real.sqrt (∫ x, g n x ^ 2 ∂μ n) := by
      calc
        _ ≤ ∫ x, |(f n x - g n x) * g n x| ∂μ n := by
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (f := fun x => (f n x - g n x) * g n x))
        _ ≤ _ := integral_abs_mul_le_sqrt_integral_sq ((hf n).sub (hg n)) (hg n)
    apply squeeze_zero_norm hbound
    simpa only [Function.comp_apply, Real.sqrt_zero, zero_mul] using
      ((Real.continuous_sqrt.tendsto 0).comp herr).mul
        ((Real.continuous_sqrt.tendsto a).comp hgg)
  have he (n : ℕ) : (∫ x, f n x ^ 2 ∂μ n) =
      (∫ x, (f n x - g n x) ^ 2 ∂μ n) +
        2 * (∫ x, (f n x - g n x) * g n x ∂μ n) + ∫ x, g n x ^ 2 ∂μ n := by
    have hd : Integrable (fun x => (f n x - g n x) ^ 2) (μ n) :=
      ((hf n).sub (hg n)).integrable_sq
    have hp : Integrable (fun x => (f n x - g n x) * g n x) (μ n) :=
      memLp_one_iff_integrable.mp (((hf n).sub (hg n)).mul (hg n))
    have hsum : Integrable (fun x =>
        (f n x - g n x) ^ 2 + 2 * ((f n x - g n x) * g n x)) (μ n) :=
      hd.add (hp.const_mul 2)
    rw [← integral_const_mul, ← integral_add hd (hp.const_mul 2),
      ← integral_add hsum (hg n).integrable_sq]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by ring
  simp_rw [he]
  simpa only [mul_zero, zero_add] using (herr.add (hpair.const_mul 2)).add hgg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Smooth compact recovery on the original volume observations and maps,
with energy limsup bounded by the actual local asymptotic-slope integral. -/
theorem exists_measured_smooth_recovery_with_asymptoticSlope_energy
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
    :
    let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
    let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
    ∀ (σ : ∀ n, FiniteMeasure (Metric.closedBall (o n) R)) (c : ℕ → ℝ≥0),
    (∀ n, (σ n : Measure (Metric.closedBall (o n) R)).map Subtype.val =
      c n • (riemannianVolumeMeasure I (M n) (g n)).restrict (Metric.ball (o n) R)) →
    (∀ n, Measurable (F n)) → ∀ (ν : FiniteMeasure Y),
    Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 ν) →
    ∃ u : ∀ n, M n → ℝ,
      (∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u n)) ∧ (∀ n, HasCompactSupport (u n)) ∧
      (∀ n, tsupport (u n) ⊆ Metric.ball (o n) R) ∧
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
            (∫ y, (asymptoticLipschitz φ y).toReal ^ 2 ∂(ν : Measure Y)) + ε := by
  let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
  let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
  dsimp only
  intro σ c hσ hFm ν hweak
  have hσac (n : ℕ) : (σ n : Measure (Metric.closedBall (o n) R)).map Subtype.val ≪
      riemannianVolumeMeasure I (M n) (g n) := by
    rw [hσ n]
    exact Measure.absolutelyContinuous_restrict.smul_left (c n)
  obtain ⟨K, u, hu, huc, hus, _, hei, he, hui, hulim, _, hE⟩ :=
    exists_measured_recovery_with_asymptoticSlope_energy M g hmetric o z hR htb hbB hBR
      δ hδ hδlim F hbase hdist hdense φ hφ hsupp σ hσac hFm ν hweak
  have huiLip (n : ℕ) (x y : M n) : edist (u n x) (u n y) ≤
      (K n : ℝ≥0∞) * riemannianEDistOf (g n) x y := by
    rw [← hmetric n]
    exact (hu n).edist_le_mul x y
  obtain ⟨v, hv, hvc, hvs, hvi, hdi, hdlim, hEi, hEbound⟩ :=
    exists_smooth_recovery_on_volume_observations M g (fun n => Metric.ball (o n) R)
      (fun n => Metric.closedBall (o n) R) u K huiLip huc hus
      (fun n => (σ n : Measure (Metric.closedBall (o n) R))) c
      (fun _ => isClosed_closedBall.measurableSet) hσ
  have hum (n : ℕ) : MemLp (fun x : Metric.closedBall (o n) R => u n x) 2
      (σ n : Measure _) :=
    (memLp_two_iff_integrable_sq
      ((hu n).continuous.comp continuous_subtype_val).aestronglyMeasurable).mpr (hui n)
  have hvm (n : ℕ) : MemLp (fun x : Metric.closedBall (o n) R => v n x) 2
      (σ n : Measure _) :=
    (memLp_two_iff_integrable_sq
      ((hv n).continuous.comp continuous_subtype_val).aestronglyMeasurable).mpr (hvi n)
  have hφm (n : ℕ) : MemLp (fun x => φ (F n x)) 2 (σ n : Measure _) :=
    MemLp.of_bound (φ.continuous.measurable.comp (hFm n)).aestronglyMeasurable ‖φ‖
      (Eventually.of_forall fun x => φ.norm_coe_le_norm _)
  have hvφi (n : ℕ) :
      Integrable (fun x : Metric.closedBall (o n) R => (v n x - φ (F n x)) ^ 2)
      (σ n : Measure _) := ((hvm n).sub (hφm n)).integrable_sq
  have hvφlim : Tendsto (fun n => ∫ x : Metric.closedBall (o n) R, (v n x - φ (F n x)) ^ 2
      ∂(σ n : Measure _)) atTop (𝓝 0) := by
    have hbound (n : ℕ) :
        (∫ x : Metric.closedBall (o n) R, (v n x - φ (F n x)) ^ 2 ∂(σ n : Measure _)) ≤
        2 * (∫ x : Metric.closedBall (o n) R, (v n x - u n x) ^ 2 ∂(σ n : Measure _)) +
          2 * (∫ x : Metric.closedBall (o n) R, (u n x - φ (F n x)) ^ 2 ∂(σ n : Measure _)) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hdi n).const_mul 2) ((hei n).const_mul 2)]
      apply integral_mono (hvφi n) (((hdi n).const_mul 2).add ((hei n).const_mul 2))
      intro x
      change (v n x - φ (F n x)) ^ 2 ≤
        2 * (v n x - u n x) ^ 2 + 2 * (u n x - φ (F n x)) ^ 2
      nlinarith only [sq_nonneg (v n x - 2 * u n x + φ (F n x))]
    apply squeeze_zero (fun n => integral_nonneg (fun _ => sq_nonneg _)) hbound
    simpa only [mul_zero, add_zero] using (hdlim.const_mul 2).add (he.const_mul 2)
  have hvnorm := tendsto_integral_sq_of_sq_error
    (fun n => (σ n : Measure (Metric.closedBall (o n) R)))
    (fun n x => v n x) (fun n x => u n x) hvm hum hdlim hulim
  refine ⟨v, hv, hvc, hvs, hvφi, hvφlim, hvi, hvnorm, hEi, ?_⟩
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hη := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hhalf)
  filter_upwards [hE (ε / 2) hhalf, hη] with n hn hηn
  exact (hEbound n).trans (by linarith)

end RicciFlow.Analysis.Estimates
