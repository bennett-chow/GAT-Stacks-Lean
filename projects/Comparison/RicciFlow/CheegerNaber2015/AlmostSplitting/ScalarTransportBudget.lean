/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Function.L2Space
import RicciFlow.CheegerNaber2015.AlmostSplitting.ScalarLevel
import RicciFlow.CheegerNaber2015.Laplacian.SplittingGramBound
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.SquareMeanAbsolute
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.ShiftedBallComparison

/-! # Off-center harmonic gradient transport error from an original splitting ball -/

noncomputable section

open Set Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] [ConnectedSpace M] in
/-- The original squared Gram inequality controls the unnormalized L¹
unit-gradient defect for each coordinate, independently of the target rank. -/
theorem IsComponentSplittingOnBall.lintegral_normGradSq_sub_one_le
    {g : SmoothRiemannianMetric I M} {p : M} {S δ : ℝ} {k : ℕ} {u : Fin k → M → ℝ}
    (hu : IsComponentSplittingOnBall g u p S δ) (j : Fin k) :
    let μ := riemannianVolumeMeasure I M g
    (∫⁻ y in riemannianBallOf g p S, ‖normGradSqFun g (u j) y - 1‖ₑ ∂μ) ≤
      ENNReal.ofReal δ * μ (riemannianBallOf g p S) := by
  let μ := riemannianVolumeMeasure I M g
  let U := riemannianBallOf g p S
  let G : M → ℝ := fun y => normGradSqFun g (u j) y - 1
  let : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr hu.mass_ne_top
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hGc : ContinuousOn G U :=
    (contMDiffOn_inner_gradFun g hU (hu.smooth j) (hu.smooth j)).continuousOn.sub continuousOn_const
  have hg : IntegrableOn (fun y => G y ^ 2) U μ ∧ (∫ y in U, G y ^ 2 ∂μ) < δ ^ 2 * μ.real U := by
    simpa only [reduceIte, normGradSqFun_def, G, U, μ] using hu.integral_gram_error_sq_lt j j
  have hGi := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    ((memLp_two_iff_integrable_sq (hGc.aestronglyMeasurable hU.measurableSet)).mpr hg.1)
  have hmass : (μ.restrict U).real univ = μ.real U := by
    simp only [measureReal_def, Measure.restrict_apply_univ]
  have hmean := integral_abs_le_mul_measureReal_of_integral_sq_le (μ.restrict U) G hGi hg.1
    (by rw [hmass]; exact ENNReal.toReal_pos hu.mass_ne_zero hu.mass_ne_top) hu.tolerance_pos.le
    (by rw [hmass]; exact hg.2.le)
  have hh := ENNReal.ofReal_le_ofReal hmean
  rw [hmass, ENNReal.ofReal_mul hu.tolerance_pos.le, measureReal_def,
    ENNReal.ofReal_toReal hu.mass_ne_top] at hh
  simpa only [← Real.norm_eq_abs, ofReal_integral_norm_eq_lintegral_enorm hGi] using hh

/-- Bishop–Gromov comparison at the original and shifted centers controls
the actual average cost for harmonic transport starting anywhere in B_P(p). -/
theorem IsComponentSplittingOnBall.shifted_gradient_transport_budget
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g) {p x : M}
    {P S ρ q L δ : ℝ} (hP : 0 < P) (hPS : P ≤ S) (hρ : 0 < ρ) (hρP : ρ ≤ 2 * P)
    (hq : 0 ≤ q) (hL : 0 ≤ L) {k : ℕ} {u : Fin k → M → ℝ}
    (hu : IsComponentSplittingOnBall g u p S δ) (j : Fin k)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g p (max S (3 * P)))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) (hx : x ∈ riemannianClosedBallOf g p P) :
    let V := hyperbolicRadialVolume q (Module.finrank ℝ E - 1)
    let μ := riemannianVolumeMeasure I M g
    (μ (riemannianBallOf g x ρ))⁻¹ * ENNReal.ofReal (2 * L) *
      (∫⁻ y in riemannianBallOf g p S, ‖normGradSqFun g (u j) y - 1‖ₑ ∂μ) ≤
      ENNReal.ofReal (2 * L * δ * ((V S / V P) * (V (2 * P) / V ρ))) := by
  let V := hyperbolicRadialVolume q (Module.finrank ℝ E - 1)
  let D := (V S / V P) * (V (2 * P) / V ρ)
  let μ := riemannianVolumeMeasure I M g
  let A := riemannianBallOf g x ρ
  let U := riemannianBallOf g p S
  obtain ⟨hA0, hAfin⟩ := riemannianBall_volume_ne_zero_ne_top g hg x hρ
  have hv : μ U ≤ ENNReal.ofReal D * μ A :=
    riemannianBall_volume_le_shifted_hyperbolic_ratio g hg p hq hP hPS hρ hρP hRic hx
  calc
    _ ≤ (μ A)⁻¹ * ENNReal.ofReal (2 * L) * (ENNReal.ofReal δ * (ENNReal.ofReal D * μ A)) :=
      mul_le_mul' le_rfl ((hu.lintegral_normGradSq_sub_one_le j).trans (mul_le_mul' le_rfl hv))
    _ = (ENNReal.ofReal (2 * L) * ENNReal.ofReal δ * ENNReal.ofReal D) *
        ((μ A)⁻¹ * μ A) := by ac_rfl
    _ = _ := by
      rw [ENNReal.inv_mul_cancel hA0 hAfin, mul_one,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * L),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hu.tolerance_pos.le)]

end DifferentialGeometry
