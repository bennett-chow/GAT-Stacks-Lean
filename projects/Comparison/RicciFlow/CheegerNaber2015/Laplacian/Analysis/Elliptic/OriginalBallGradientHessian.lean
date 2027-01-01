/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.RicciBallHessianEnergy
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.SquareMeanAbsolute
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import Mathlib.MeasureTheory.Function.L2Space

/-! Original gradient-energy errors force interior Hessian errors without a Hessian premise. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Analysis

/-- The dimensional coefficient in the original B2 to closed B(7/4) Hessian estimate. -/
def originalBallHessianErrorBound (n : ℕ) : ℝ :=
  8 * ricciCutoffGapBound n + 2 * ((n - 1 : ℕ) : ℝ)

/-- The Hessian error coefficient is positive in positive dimension. -/
theorem original_ball_hessian_error_bound_pos {n : ℕ} (hn : 0 < n) :
    0 < originalBallHessianErrorBound n := by
  have hC := ricci_cutoff_gap_bound_pos hn
  unfold originalBallHessianErrorBound
  positivity
end DifferentialGeometry.Analysis
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Integral.Measure Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original square-mean gradient error and local Ricci bound imply actual
Hessian integrability and a dimensional interior energy estimate. No pointwise
gradient bound, Hessian estimate or cutoff is an input. -/
theorem integral_original_closedBall_hessian_le_gradient_error
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)))
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o 2))
    (hharm : ∀ x ∈ riemannianBallOf g o 2, laplacian (LeviCivita g) g u x = 0)
    (hGi : IntegrableOn (fun x => (normGradSqFun g u x - 1) ^ 2)
      (riemannianBallOf g o 2) (riemannianVolumeMeasure I M g))
    (hG : (∫ x in riemannianBallOf g o 2, (normGradSqFun g u x - 1) ^ 2
      ∂riemannianVolumeMeasure I M g) ≤
      δ ^ 2 * (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 2)) :
    IntegrableOn (fun x => normSq0S g x 2 (hessTensorAt g u x))
      (riemannianClosedBallOf g o (7 / 4)) (riemannianVolumeMeasure I M g) ∧
    (∫ x in riemannianClosedBallOf g o (7 / 4), normSq0S g x 2 (hessTensorAt g u x)
      ∂riemannianVolumeMeasure I M g) ≤
      originalBallHessianErrorBound (Module.finrank ℝ E) * δ *
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 2) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let U := riemannianBallOf g o 2
  let K := riemannianClosedBallOf g o (15 / 8)
  let e := normGradSqFun g u
  let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hK : IsCompact K := hg.closedEBall_isCompact o _
  have hKU : K ⊆ U := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num))
  have hmass := riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 2)
  have hUpos : 0 < μ.real U := ENNReal.toReal_pos hmass.1 hmass.2
  let : IsFiniteMeasure (μ.restrict U) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hmass.2.lt_top⟩
  have hec : ContinuousOn e U := (contMDiffOn_inner_gradFun g hU hu hu).continuousOn
  have herrc : ContinuousOn (fun x => e x - 1) U := hec.sub continuousOn_const
  have herr : IntegrableOn (fun x => e x - 1) U μ :=
    ((memLp_two_iff_integrable_sq (herrc.aestronglyMeasurable hU.measurableSet)).mpr hGi).integrable
      (by norm_num)
  have herrU : (∫ x in U, |e x - 1| ∂μ) ≤ δ * μ.real U := by
    simpa only [Measure.real, Measure.restrict_apply_univ] using!
      integral_abs_le_mul_measureReal_of_integral_sq_le (μ.restrict U) _ herr hGi
        (by simpa only [Measure.real, Measure.restrict_apply_univ] using! hUpos) hδ
        (by simpa only [Measure.real, Measure.restrict_apply_univ] using! hG)
  have herrK : (∫ x in K, |e x - 1| ∂μ) ≤ δ * μ.real U :=
    (setIntegral_mono_set herr.abs (Eventually.of_forall (fun _ => abs_nonneg _))
      (Eventually.of_forall hKU)).trans herrU
  have heK : IntegrableOn e K μ := (hec.mono hKU).integrableOn_compact hK
  have herrUi : IntegrableOn (fun x => |e x - 1|) U μ := herr.abs
  have herrKi : IntegrableOn (fun x => |e x - 1|) K μ := herrUi.mono_set hKU
  have heBound : (∫ x in K, e x ∂μ) ≤ 2 * μ.real U := by
    have hh : (∫ x in K, e x ∂μ) ≤ ∫ x in K, |e x - 1| + 1 ∂μ := by
      apply setIntegral_mono_on heK (herrKi.add (integrableOn_const hK.measure_lt_top.ne))
        hK.measurableSet
      intro x _
      change e x ≤ |e x - 1| + 1
      linarith [le_abs_self (e x - 1)]
    rw [integral_add herrKi (integrableOn_const hK.measure_lt_top.ne)] at hh
    simp only [integral_const, smul_eq_mul, mul_one] at hh
    simp only [Measure.real, Measure.restrict_apply_univ] at hh
    change (∫ x in K, e x ∂μ) ≤ (∫ x in K, |e x - 1| ∂μ) + μ.real K at hh
    have hvol : μ.real K ≤ μ.real U := measureReal_mono hKU hmass.2
    nlinarith [mul_le_mul_of_nonneg_right hδ1 (measureReal_nonneg (μ := μ) (s := U))]
  have hRic' : ricciBoundedBelowOn g U (-(m * δ)) := by
    simpa only [m, U, mul_neg] using! hRic
  obtain ⟨hHi, hH⟩ := integral_closedBall_hessian_le_of_ricci_gradient_oscillation
    g hg hn o (a := 7 / 4) (b := 2) (by norm_num) (by norm_num) (by norm_num)
    (mul_nonneg hm hδ) (by nlinarith) hRic' hu hharm 1
  have hcoef : 0 ≤ 8 * ricciCutoffGapBound (Module.finrank ℝ E) :=
    mul_nonneg (by norm_num) (ricci_cutoff_gap_bound_pos (NeZero.pos _)).le
  norm_num only [show ((7 : ℝ) / 4 + 2) / 2 = 15 / 8 by norm_num,
    show (2 - (7 : ℝ) / 4) ^ 2 = 1 / 16 by norm_num, div_div, div_div_eq_mul_div] at hH
  have hH' : (∫ x in riemannianClosedBallOf g o (7 / 4),
      normSq0S g x 2 (hessTensorAt g u x) ∂μ) ≤
      (8 * ricciCutoffGapBound (Module.finrank ℝ E)) * (∫ x in K, |e x - 1| ∂μ) +
        (m * δ) * (∫ x in K, e x ∂μ) := by
    convert hH using 1
    dsimp only [K, e, μ]
    ring
  refine ⟨hHi, hH'.trans ?_⟩
  calc
    _ ≤ (8 * ricciCutoffGapBound (Module.finrank ℝ E)) * (δ * μ.real U) +
        (m * δ) * (2 * μ.real U) :=
      add_le_add (mul_le_mul_of_nonneg_left herrK hcoef)
        (mul_le_mul_of_nonneg_left heBound (mul_nonneg hm hδ))
    _ = _ := by dsimp only [originalBallHessianErrorBound, m, U, μ]; ring
end DifferentialGeometry
