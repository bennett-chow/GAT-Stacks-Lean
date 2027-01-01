/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.BallMass
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.OriginalBounds
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.RadialKernel
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-! # A common integrable bound for Gram and Hessian errors on the native ball -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal Manifold

namespace DifferentialGeometry.Schwarzschild

private local instance : MeasurableSpace chartDomain := borel _
private local instance : BorelSpace chartDomain := ⟨rfl⟩

def outerX : Set E2 := ball 0 2

def outerY : Set E3 := {y | Real.exp (-1) ≤ ‖y‖} ∩ ball 0 (Real.exp 1)

def outerBox := outerX ×ˢ outerY

theorem measurableSet_outerBox : MeasurableSet outerBox :=
  measurableSet_ball.prod ((isClosed_le continuous_const continuous_norm).measurableSet.inter
    measurableSet_ball)

theorem volume_outerY_ne_top : volume outerY ≠ ⊤ :=
  (measure_mono (inter_subset_right (s := {y : E3 | Real.exp (-1) ≤ ‖y‖}))).trans_lt
    measure_ball_lt_top |>.ne

theorem measurableSet_splitBall {m : ℝ} (hm : 0 < m) (e : Direction) :
    MeasurableSet (splitBall hm e) :=
  (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist (metric m hm) (boltLine e 0))
    continuous_const).measurableSet

theorem splitBall_subset_outerBox {m : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1 / 4) (e : Direction) :
    splitBall hm e ⊆ productCoord ⁻¹' outerBox := by
  intro z hz
  obtain ⟨hR,hT⟩ := ball_subset_cylinder hm hm₁ e hz
  rw [radius_ofCartesian,cartRadius_eq] at hR
  change |Real.log ‖polarL z.val‖| ≤ 1/4 at hT
  have hplane : ‖planeL z.val‖^2/(4*m) ≤ 1/2 := by linarith
  rw [div_le_iff₀ (by positivity)] at hplane
  have hx : ‖planeL z.val‖ < 2 := by nlinarith [sq_nonneg (‖planeL z.val‖-1)]
  have hl := Real.exp_le_exp.mpr (show -1 ≤ Real.log ‖polarL z.val‖ by linarith [(abs_le.mp hT).1])
  have hu := Real.exp_lt_exp.mpr (show Real.log ‖polarL z.val‖ < 1 by linarith [(abs_le.mp hT).2])
  rw [Real.exp_log (norm_pos_iff.mpr (polarL_ne_zero z))] at hl hu
  exact ⟨mem_ball_zero_iff.mpr hx,hl,mem_ball_zero_iff.mpr hu⟩

def errorMajor (m r : ℝ) : ℝ := 2*(m/r^2)^2 + 40*m^2/r^2

theorem measurable_errorMajor (m : ℝ) :
    Measurable (fun w : E2 × E3 => errorMajor m (productRadius m w.1)) := by
  have h : Measurable (fun w : E2 × E3 => productRadius m w.1) :=
    (measurable_productRadius m).comp measurable_fst
  unfold errorMajor
  fun_prop

theorem gram_error_le_major {m : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1 / 4) (e : Direction)
    (a b : Fin 3) {z : chartDomain} (hz : z ∈ splitBall hm e) :
    (originalGram hm e a b z - (if a = b then 1 else 0))^2 ≤
      errorMajor m (productRadius m (productCoord z).1) := by
  rw [← cartRadius_productRadius]
  apply (small_ball_squared_gram_error hm hm₁ e a b hz).trans
  unfold errorMajor
  have h : 9*m^2/(cartRadius m z.val)^2 ≤ 40*m^2/(cartRadius m z.val)^2 := by
    gcongr; norm_num
  linarith only [h,sq_nonneg (m/(cartRadius m z.val)^2)]

theorem hessian_energy_le_major {m : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1 / 4) (e : Direction)
    (a : Fin 3) {z : chartDomain} (hz : z ∈ splitBall hm e) :
    originalHessEnergy hm e a z ≤ errorMajor m (productRadius m (productCoord z).1) := by
  have hR := (ball_subset_cylinder hm hm₁ e hz).1
  rw [radius_ofCartesian] at hR
  have hr := cartRadius_pos hm z.val
  have hR₂ : (cartRadius m z.val)^2 ≤ 1 := by
    apply (sq_le_one_iff_abs_le_one _).mpr
    rw [abs_of_pos hr]; linarith
  rw [← cartRadius_productRadius]
  apply (global_hessian_energy hm e a z).trans
  unfold errorMajor
  apply add_le_add_right
  rw [le_div_iff₀ (sq_pos_of_pos hr)]
  exact mul_le_of_le_one_right (by positivity) hR₂

def polarWeight : ℝ := 1 / (Real.exp (-1))^3

theorem polarWeight_pos : 0 < polarWeight := by unfold polarWeight; positivity

theorem density_times_major {m : ℝ} (hm : 0 < m) {w : E2 × E3} (hw : w ∈ outerBox) :
    productDensity m w * errorMajor m (productRadius m w.1) ≤
      polarWeight * (2*(m^2/(productRadius m w.1)^2) + 40*m^2) := by
  let r := productRadius m w.1
  have hr : 0 < r := by dsimp [r,productRadius]; positivity
  have hy : 0 < ‖w.2‖ := (Real.exp_pos _).trans_le hw.2.1
  have hY : 1/‖w.2‖^3 ≤ polarWeight :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (Real.exp_pos _).le hw.2.1 3)
  calc
    productDensity m w * errorMajor m r = 1/‖w.2‖^3 * (2*(m^2/r^2) + 40*m^2) := by
      change (r^2/‖w.2‖^3) * (2*(m/r^2)^2 + 40*m^2/r^2) = _
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hY (by positivity)

end DifferentialGeometry.Schwarzschild
