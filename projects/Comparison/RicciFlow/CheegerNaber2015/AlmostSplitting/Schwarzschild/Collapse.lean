/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.OuterBlock

/-! # Quantitative collapse of the unit ball in the complete Ricci-flat family -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Schwarzschild

private local instance : MeasurableSpace chartDomain := borel _
private local instance : BorelSpace chartDomain := ⟨rfl⟩

def scaledDisk (m : ℝ) : Set E2 := ball 0 (Real.sqrt m * 2)

def shrinkingCylinder (m : ℝ) : Set (E2 × E3) := scaledDisk m ×ˢ outerY

theorem measurableSet_shrinkingCylinder (m : ℝ) : MeasurableSet (shrinkingCylinder m) :=
  measurableSet_ball.prod ((isClosed_le continuous_const continuous_norm).measurableSet.inter
    measurableSet_ball)

theorem unitBall_subset_shrinkingCylinder {m : ℝ} (hm : 0 < m) (e : Direction) :
    riemannianBallOf (metric m hm) (boltLine e 0) 1 ⊆ productCoord ⁻¹' shrinkingCylinder m := by
  intro z hz
  change riemannianEDistOf _ _ _ < ENNReal.ofReal 1 at hz
  have ha := (axial_dist_lower hm (boltLine e 0) z).trans_lt hz
  have hr := (radius_dist_lower hm (boltLine e 0) z).trans_lt hz
  rw [axial_boltLine,zero_sub,abs_neg,axial_eq] at ha
  rw [cartRadius_boltLine,cartRadius_eq] at hr
  have ha' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mp ha
  have hr' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mp hr
  have hrad : ‖planeL z.val‖^2/(4*m) < 1 := by linarith [(abs_lt.mp hr').1]
  rw [div_lt_iff₀ (by positivity),one_mul] at hrad
  have hX : ‖planeL z.val‖ < Real.sqrt m * 2 := by
    apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith [Real.sq_sqrt hm.le]
  change |Real.log ‖polarL z.val‖| < 1 at ha'
  have hL := Real.exp_le_exp.mpr (abs_lt.mp ha').1.le
  have hU := Real.exp_lt_exp.mpr (abs_lt.mp ha').2
  rw [Real.exp_log (norm_pos_iff.mpr (polarL_ne_zero z))] at hL hU
  exact ⟨mem_ball_zero_iff.mpr hX,hL,mem_ball_zero_iff.mpr hU⟩

theorem volume_shrinkingCylinder {m : ℝ} (hm : 0 < m) :
    volume (shrinkingCylinder m) = ENNReal.ofReal m * (volume outerX * volume outerY) := by
  change (volume.prod volume) (scaledDisk m ×ˢ outerY) = _
  rw [Measure.prod_prod]
  unfold scaledDisk outerX
  rw [Measure.addHaar_ball_mul_of_pos volume _ (Real.sqrt_pos.mpr hm),
    finrank_euclideanSpace_fin,Real.sq_sqrt hm.le,mul_assoc]

def unitMassConstant := ENNReal.ofReal (4*polarWeight) * (volume outerX * volume outerY)

theorem unitMassConstant_ne_top : unitMassConstant ≠ ⊤ := by
  have hx : volume outerX ≠ ⊤ := measure_ball_lt_top.ne
  have hy := volume_outerY_ne_top
  unfold unitMassConstant
  finiteness

theorem volume_unitBall_upper {m : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1) (e : Direction) :
    metricVolume hm (riemannianBallOf (metric m hm) (boltLine e 0) 1) ≤
      ENNReal.ofReal m * unitMassConstant := by
  let S := shrinkingCylinder m
  have hS := measurableSet_shrinkingCylinder m
  have hcoord := setLIntegral_productCoord hm hS (F := fun _ => 1) measurable_const
  simp only [lintegral_const,Measure.restrict_apply_univ,one_mul,mul_one] at hcoord
  have hDensity (w : E2 × E3) (hw : w ∈ S) : productDensity m w ≤ 4*polarWeight := by
    have hX : ‖w.1‖ < Real.sqrt m*2 := mem_ball_zero_iff.mp hw.1
    have hX' := (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hX
    have hr : productRadius m w.1 ≤ 2 := by
      unfold productRadius
      have hdiv : ‖w.1‖^2/(4*m) ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.sq_sqrt hm.le]
      linarith
    have hr' : 0 ≤ productRadius m w.1 := by unfold productRadius; positivity
    have hh := (sq_le_sq₀ hr' (by norm_num)).mpr hr
    have hY : 1/‖w.2‖^3 ≤ polarWeight :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (Real.exp_pos _).le hw.2.1 3)
    unfold productDensity
    rw [div_eq_mul_inv,← one_div]
    exact mul_le_mul (by linarith) hY (by positivity) (by norm_num)
  apply (measure_mono (μ := metricVolume hm) (unitBall_subset_shrinkingCylinder hm e)).trans
  rw [hcoord]
  apply (setLIntegral_mono' hS (fun w hw => ENNReal.ofReal_le_ofReal (hDensity w hw))).trans_eq
  rw [lintegral_const,Measure.restrict_apply_univ,volume_shrinkingCylinder hm]
  unfold unitMassConstant
  ac_rfl

end DifferentialGeometry.Schwarzschild
