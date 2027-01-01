/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.MeasureTheory.Function.Jacobian
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeBlowup

/-! # The physical slice-mass bound under the actual coordinate dilation -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
namespace RicciFlow.VolumeDichotomy.Closing

/-- A positive coordinate dilation preserves the slice-mass upper bound,
with its genuine dimensional Jacobian. This applies to the kernel times
the evolving physical chart-volume density, without a global extension
mass assumption. -/
theorem dilated_slice_mass_le_one
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [Measure.IsAddHaarMeasure μ]
    (r : ℝ) (hr : 0 < r) (x₀ : V) (R : ℝ) (K J : V → ℝ)
    (hmass : (∫⁻ y in Metric.ball x₀ (r * R), ENNReal.ofReal (K y * J y) ∂μ) ≤ 1) :
    (∫⁻ x in Metric.ball (0 : V) R,
      ENNReal.ofReal ((r ^ Module.finrank ℝ V * K (x₀ + r • x)) * J (x₀ + r • x)) ∂μ) ≤ 1 := by
  let T : V → V := fun x => x₀ + r • x
  let L : V →L[ℝ] V := r • ContinuousLinearMap.id ℝ V
  have hderiv (x : V) : HasFDerivAt T L x := by
    simpa only [T, L, smul_apply, ContinuousLinearMap.id_apply] using
      (L.hasFDerivAt.const_add x₀)
  have hinj : Function.Injective T := by
    intro x y hxy
    have h := congrArg (fun v : V => r⁻¹ • v) (add_left_cancel hxy)
    simpa only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using h
  have hsub : T '' Metric.ball (0 : V) R ⊆ Metric.ball x₀ (r * R) := by
    rintro y ⟨x, hx, rfl⟩
    have hx' : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    change dist (x₀ + r • x) x₀ < r * R
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_mul_of_pos_left hx' hr
  have hdet : |L.det| = r ^ Module.finrank ℝ V := by
    simp [L, ContinuousLinearMap.det, LinearMap.det_smul,
      abs_of_nonneg (pow_nonneg hr.le _)]
  have hc : (∫⁻ y in T '' Metric.ball (0 : V) R, ENNReal.ofReal (K y * J y) ∂μ) =
      ∫⁻ x in Metric.ball (0 : V) R,
        ENNReal.ofReal |L.det| * ENNReal.ofReal (K (T x) * J (T x)) ∂μ :=
    lintegral_image_eq_lintegral_abs_det_fderiv_mul
    μ measurableSet_ball
    (fun x _ => (hderiv x).hasFDerivWithinAt) hinj.injOn
    (fun y => ENNReal.ofReal (K y * J y))
  rw [hdet] at hc
  have heq (x : V) :
      ENNReal.ofReal ((r ^ Module.finrank ℝ V * K (T x)) * J (T x)) =
        ENNReal.ofReal (r ^ Module.finrank ℝ V) * ENNReal.ofReal (K (T x) * J (T x)) := by
    rw [mul_assoc, ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  change (∫⁻ x in Metric.ball (0 : V) R,
    ENNReal.ofReal ((r ^ Module.finrank ℝ V * K (T x)) * J (T x)) ∂μ) ≤ 1
  simp_rw [heq]
  exact hc.symm.le.trans ((lintegral_mono_set hsub).trans hmass)

/-- The native chart coordinate type has exactly the native chart dimension,
including its library-prescribed nested finrank normalization. -/
theorem regularNativeCoordinate_finrank
    {I : Set ℝ} {F : Bamler.MetricFlow I} (φ : F.RegularChart) :
    Module.finrank ℝ φ.Coord = φ.dim := by
  simp [Bamler.MetricFlow.RegularChart.Coord]

end RicciFlow.VolumeDichotomy.Closing
