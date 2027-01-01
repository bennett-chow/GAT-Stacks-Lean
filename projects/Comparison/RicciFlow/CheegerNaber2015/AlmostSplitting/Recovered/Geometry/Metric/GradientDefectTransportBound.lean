/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.SquareMeanAbsolute
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalVolumeRatio
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! Original mean-square gradient defects control transport averages without noncollapse. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original normalized square-error bound and local Ricci comparison
bound the actual trajectory-selection error. No lower volume bound is needed. -/
theorem gradient_defect_transport_bound_of_local_ricci
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {ρ R q L δ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) (hq : 0 ≤ q)
    (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) ∞ f (riemannianBallOf g o R))
    (hGi : IntegrableOn (fun y =>
      (g.inner y (gradFun g f y) (gradFun g f y) - 1) ^ 2)
        (riemannianBallOf g o R) (riemannianVolumeMeasure I M g))
    (hG : (∫ y in riemannianBallOf g o R,
      (g.inner y (gradFun g f y) (gradFun g f y) - 1) ^ 2
        ∂riemannianVolumeMeasure I M g) ≤
      δ ^ 2 * (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R)) :
    ((riemannianVolumeMeasure I M g) (riemannianBallOf g o ρ))⁻¹ *
      ENNReal.ofReal (2 * L) *
      (∫⁻ y in riemannianBallOf g o R,
        ‖g.inner y (gradFun g f y) (gradFun g f y) - 1‖ₑ
          ∂riemannianVolumeMeasure I M g) ≤
      ENNReal.ofReal (2 * L * δ *
        (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R /
          hyperbolicRadialVolume q (Module.finrank ℝ E - 1) ρ)) := by
  let μ := riemannianVolumeMeasure I M g
  let A := riemannianBallOf g o ρ
  let U := riemannianBallOf g o R
  let G : M → ℝ := fun y => g.inner y (gradFun g f y) (gradFun g f y) - 1
  let D := hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R /
    hyperbolicRadialVolume q (Module.finrank ℝ E - 1) ρ
  have hD : 0 < D := div_pos (hyperbolicRadialVolume_pos hq (hρ.trans_le hρR))
    (hyperbolicRadialVolume_pos hq hρ)
  obtain ⟨hA0, hAfin⟩ := riemannianBall_volume_ne_zero_ne_top g hg o hρ
  obtain ⟨hU0, hUfin⟩ := riemannianBall_volume_ne_zero_ne_top g hg o (hρ.trans_le hρR)
  let : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr hUfin
  have hU : IsOpen U :=
    isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g o) continuous_const
  have hGc : ContinuousOn G U :=
    (contMDiffOn_inner_gradFun g hU hf hf).continuousOn.sub continuousOn_const
  have hGi1 : IntegrableOn G U μ :=
    MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      ((memLp_two_iff_integrable_sq (hGc.aestronglyMeasurable hU.measurableSet)).mpr hGi)
  have hmass : (μ.restrict U).real univ = μ.real U := by
    simp only [measureReal_def, Measure.restrict_apply_univ]
  have hmean := integral_abs_le_mul_measureReal_of_integral_sq_le
    (μ.restrict U) G hGi1 hGi (by rw [hmass]; exact ENNReal.toReal_pos hU0 hUfin) hδ
    (by simpa only [hmass] using hG)
  have hL1 : (∫⁻ y in U, ‖G y‖ₑ ∂μ) ≤ ENNReal.ofReal δ * μ U := by
    have hh := ENNReal.ofReal_le_ofReal hmean
    rw [hmass, ENNReal.ofReal_mul hδ, measureReal_def,
      ENNReal.ofReal_toReal hUfin] at hh
    simpa only [← Real.norm_eq_abs, ofReal_integral_norm_eq_lintegral_enorm hGi1] using hh
  have hvol : μ U ≤ ENNReal.ofReal D * μ A :=
    riemannianBallOf_volume_le_hyperbolic_ratio g hg o hq hρ hρR hRic
  change (μ A)⁻¹ * ENNReal.ofReal (2 * L) * (∫⁻ y in U, ‖G y‖ₑ ∂μ) ≤ _
  calc
    _ ≤ (μ A)⁻¹ * ENNReal.ofReal (2 * L) * (ENNReal.ofReal δ * μ U) :=
      mul_le_mul' le_rfl hL1
    _ ≤ (μ A)⁻¹ * ENNReal.ofReal (2 * L) *
        (ENNReal.ofReal δ * (ENNReal.ofReal D * μ A)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl hvol)
    _ = (ENNReal.ofReal (2 * L) * ENNReal.ofReal δ * ENNReal.ofReal D) *
        ((μ A)⁻¹ * μ A) := by ac_rfl
    _ = _ := by
      rw [ENNReal.inv_mul_cancel hA0 hAfin, mul_one,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * L),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * L * δ)]
end DifferentialGeometry
