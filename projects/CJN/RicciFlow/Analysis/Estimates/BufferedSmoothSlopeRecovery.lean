/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.SlopeEnergyRecovery
import RicciFlow.Analysis.Sobolev.SupportedLocalEnergyApproximation
import RicciFlow.MeasureTheory.Integral.ScalarL2Approximation



/-! Smooth local-slope recovery with separate support and observation domains.
The functions are compactly supported inside the larger approximation ball,
while the source measures may observe a smaller volume region. Scalar L2
recovery and the actual slope-energy limsup survive localized H1 smoothing. -/

noncomputable section
open Set Metric Filter Bundle Manifold MeasureTheory
open scoped NNReal ENNReal Topology Manifold ContDiff BoundedContinuousFunction
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Smooth compact recovery on the original volume observations and maps,
with energy limsup bounded by the actual local asymptotic-slope integral. -/
theorem exists_buffered_smooth_recovery_with_asymptoticSlope_energy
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
    ∀ (σ : ∀ n, FiniteMeasure (Metric.closedBall (o n) R)) (c : ℕ → ℝ≥0)
      (V : ∀ n, Set (M n)),
    (∀ n, (σ n : Measure (Metric.closedBall (o n) R)).map Subtype.val =
      c n • (riemannianVolumeMeasure I (M n) (g n)).restrict (V n)) →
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
  intro σ c V hσ hFm ν hweak
  have hσac (n : ℕ) : (σ n : Measure (Metric.closedBall (o n) R)).map Subtype.val ≪
      riemannianVolumeMeasure I (M n) (g n) := by
    rw [hσ n]
    exact Measure.absolutelyContinuous_restrict.smul_left (c n)
  obtain ⟨K, u, hu, huc, hus, _, hei, he, _, _, _, hE⟩ :=
    exists_measured_recovery_with_asymptoticSlope_energy M g hmetric o z hR htb hbB hBR
      δ hδ hδlim F hbase hdist hdense φ hφ hsupp σ hσac hFm ν hweak
  have huiLip (n : ℕ) (x y : M n) : edist (u n x) (u n y) ≤
      (K n : ℝ≥0∞) * riemannianEDistOf (g n) x y := by
    rw [← hmetric n]
    exact (hu n).edist_le_mul x y
  have happrox (n : ℕ) := Sobolev.exists_supported_smooth_approx_on_volume_observation
    (g n) (Metric.ball (o n) R) (V n) (Metric.closedBall (o n) R)
    isClosed_closedBall.measurableSet (σ n : Measure _) (c n) (hσ n)
    (huiLip n) (huc n) (hus n) (by positivity : 0 < 1 / ((n : ℝ) + 1))
  choose v hv hvc hvs hvi hdi hd hEi hEdiff using happrox
  have hdlim : Tendsto (fun n => ∫ x : Metric.closedBall (o n) R, (v n x - u n x) ^ 2
      ∂(σ n : Measure _)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _))
      (fun n => (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hEbound (n : ℕ) :
      (∫ x : Metric.closedBall (o n) R, normGradSqFun (g n) (v n) x ∂(σ n : Measure _)) ≤
      (∫ x : Metric.closedBall (o n) R, normGradSqFun (g n) (u n) x ∂(σ n : Measure _)) +
        1 / ((n : ℝ) + 1) := by
    have hh := (abs_lt.mp (hEdiff n)).2
    linarith only [hh]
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
  have hpair := (FiniteMeasure.tendsto_integral_mul_test_of_sq_error
    σ F hFm hweak φ φ (fun n x => v n x) hvm hvφlim).2
  have hφnorm : Tendsto (fun n => ∫ x, φ (F n x) ^ 2 ∂(σ n : Measure _))
      atTop (𝓝 (∫ y, φ y ^ 2 ∂(ν : Measure Y))) := by
    have ht := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hweak (φ * φ)
    have hm (n : ℕ) : (∫ y, (φ * φ) y ∂((σ n).map (F n) : Measure Y)) =
        ∫ x, φ (F n x) ^ 2 ∂(σ n : Measure _) := by
      rw [FiniteMeasure.toMeasure_map, integral_map (hFm n).aemeasurable
        (φ * φ).continuous.aestronglyMeasurable]
      simp only [BoundedContinuousFunction.mul_apply, pow_two]
    have heq : (∫ y, (φ * φ) y ∂(ν : Measure Y)) =
        ∫ y, φ y ^ 2 ∂(ν : Measure Y) := by
      simp only [BoundedContinuousFunction.mul_apply, pow_two]
    simpa only [hm, heq] using ht
  have hvnorm : Tendsto (fun n => ∫ x : Metric.closedBall (o n) R, v n x ^ 2
      ∂(σ n : Measure _)) atTop (𝓝 (∫ y, φ y ^ 2 ∂(ν : Measure Y))) := by
    have ht := (hvφlim.add (hpair.const_mul 2)).sub hφnorm
    have heq (n : ℕ) : (∫ x : Metric.closedBall (o n) R, (v n x - φ (F n x)) ^ 2
        ∂(σ n : Measure _)) +
        2 * (∫ x : Metric.closedBall (o n) R, v n x * φ (F n x) ∂(σ n : Measure _)) -
        (∫ x, φ (F n x) ^ 2 ∂(σ n : Measure _)) =
        ∫ x : Metric.closedBall (o n) R, v n x ^ 2 ∂(σ n : Measure _) := by
      rw [integral_sq_sub_eq_of_memLp_two (hvm n) (hφm n)]
      ring
    simpa only [heq,
      show (0 : ℝ) + 2 * (∫ y, φ y * φ y ∂(ν : Measure Y)) -
          (∫ y, φ y ^ 2 ∂(ν : Measure Y)) = (∫ y, φ y ^ 2 ∂(ν : Measure Y)) by
        simp only [← pow_two]; ring] using ht
  refine ⟨v, hv, hvc, hvs, hvφi, hvφlim, hvi, hvnorm, hEi, ?_⟩
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hη := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hhalf)
  filter_upwards [hE (ε / 2) hhalf, hη] with n hn hηn
  exact (hEbound n).trans (by linarith)

end RicciFlow.Analysis.Estimates
