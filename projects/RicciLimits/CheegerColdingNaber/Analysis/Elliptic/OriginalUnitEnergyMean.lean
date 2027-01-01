/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.LocalVolumeRatio
import CheegerColdingNaber.Geometry.Measure.BallProbability
import CheegerColdingNaber.Geometry.Metric.GradientGramDerivative
import CheegerColdingNaber.Analysis.Integration.SquareMeanAbsolute
import Mathlib.MeasureTheory.Function.L2Space

/-! The actual original unit-ball mean energy tends to one from CN squared errors. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original B2 squared error controls the actual normalized B1 energy.
The dimension-only volume ratio is derived from local Ricci comparison;
harmonicity is not required for this consequence. -/
theorem abs_original_unit_ball_mean_energy_sub_one_le
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)))
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o 2))
    (hGi : IntegrableOn (fun x => (normGradSqFun g u x - 1) ^ 2)
      (riemannianBallOf g o 2) (riemannianVolumeMeasure I M g))
    (hG : (∫ x in riemannianBallOf g o 2, (normGradSqFun g u x - 1) ^ 2
      ∂riemannianVolumeMeasure I M g) ≤
      δ ^ 2 * (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 2)) :
    IntegrableOn (normGradSqFun g u) (riemannianBallOf g o 1)
      (riemannianVolumeMeasure I M g) ∧
    |(∫ x in riemannianBallOf g o 1, normGradSqFun g u x ∂riemannianVolumeMeasure I M g) /
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 1) - 1| ≤
      (hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) 2 /
        hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) 1) * δ := by
  let μ := riemannianVolumeMeasure I M g
  let U := riemannianBallOf g o 2
  let A := riemannianBallOf g o 1
  let e := normGradSqFun g u
  let C := hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) 2 /
    hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) 1
  have hC : 0 < C := div_pos
    (hyperbolicRadialVolume_pos (by norm_num) (by norm_num))
    (hyperbolicRadialVolume_pos (by norm_num) (by norm_num))
  have hR1 : ricciBoundedBelowOn g U
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
    intro x hx v
    apply le_trans _ (hRic x hx v)
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg g x v)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    norm_num only [one_pow]
    exact neg_le_neg hδ1
  have hA := riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 1)
  have hU := riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 2)
  have hmA : 0 < μ.real A := ENNReal.toReal_pos hA.1 hA.2
  have hmU : 0 < μ.real U := ENNReal.toReal_pos hU.1 hU.2
  have hmass := riemannianBallOf_volume_le_hyperbolic_ratio g hg o
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) ≤ 2) hR1
  have hratio := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA.2) hmass
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] at hratio
  change μ.real U ≤ C * μ.real A at hratio
  have hAU : A ⊆ U := riemannianBallOf_mono g o (by norm_num : (1 : ℝ) ≤ 2)
  let : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr hU.2
  have hopen : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hec : ContinuousOn e U := (contMDiffOn_inner_gradFun g hopen hu hu).continuousOn
  have herr : IntegrableOn (fun x => e x - 1) U μ :=
    ((memLp_two_iff_integrable_sq
      ((hec.sub continuousOn_const).aestronglyMeasurable hopen.measurableSet)).mpr hGi).integrable
        (by norm_num)
  have herrU : (∫ x in U, |e x - 1| ∂μ) ≤ δ * μ.real U := by
    simpa only [Measure.real, Measure.restrict_apply_univ] using
      integral_abs_le_mul_measureReal_of_integral_sq_le (μ.restrict U) _ herr hGi
        (by simpa only [Measure.real, Measure.restrict_apply_univ] using hmU) hδ
        (by simpa only [Measure.real, Measure.restrict_apply_univ] using hG)
  have hEiU : IntegrableOn e U μ := by
    have hh := herr.add (integrable_const (1 : ℝ))
    have heq : (fun x => e x - 1) + (fun _ : M => (1 : ℝ)) = e := by
      funext x
      simp only [Pi.add_apply, sub_add_cancel]
    rwa [heq] at hh
  have hEi : IntegrableOn e A μ := hEiU.mono_set hAU
  have hc : IntegrableOn (fun _ : M => (1 : ℝ)) A μ := integrableOn_const hA.2
  have hab : |∫ x in A, e x - 1 ∂μ| ≤ (C * δ) * μ.real A := by
    calc
      _ ≤ ∫ x in A, |e x - 1| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x in U, |e x - 1| ∂μ := setIntegral_mono_set herr.abs
        (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall hAU)
      _ ≤ δ * μ.real U := herrU
      _ ≤ δ * (C * μ.real A) := mul_le_mul_of_nonneg_left hratio hδ
      _ = _ := by ring
  refine ⟨hEi, ?_⟩
  have heq : (∫ x in A, e x ∂μ) / μ.real A - 1 =
      (∫ x in A, e x - 1 ∂μ) / μ.real A := by
    rw [integral_sub hEi hc, integral_const, smul_eq_mul]
    simp only [measureReal_def, Measure.restrict_apply_univ, mul_one]
    change (∫ x in A, e x ∂μ) / μ.real A - 1 =
      ((∫ x in A, e x ∂μ) - μ.real A) / μ.real A
    field_simp
  change |(∫ x in A, e x ∂μ) / μ.real A - 1| ≤ C * δ
  rw [heq, abs_div, abs_of_pos hmA]
  exact (div_le_iff₀ hmA).mpr hab
end DifferentialGeometry
