/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.ProductVolume
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.InnerBlock

/-! # A uniform positive mass per Schwarzschild parameter on the geodesic ball -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal Manifold

namespace DifferentialGeometry.Schwarzschild

private local instance : MeasurableSpace chartDomain := borel _
private local instance : BorelSpace chartDomain := ⟨rfl⟩

def splitBall {m : ℝ} (hm : 0 < m) (e : Direction) : Set chartDomain :=
  riemannianBallOf (metric m hm) (boltLine e 0) (1 / 4)

private def axisPoint : E2 := EuclideanSpace.single 0 (3/16)

def innerX (m : ℝ) : Set E2 := ball (Real.sqrt m • axisPoint) (Real.sqrt m * (1/32))

def innerY (e : Direction) : Set E3 := ball e.val (1/64)

def innerMassConstant : ℝ≥0∞ :=
  ENNReal.ofReal ((1/256:ℝ)^2 / 8) * volume (ball (0:E2) (1/32)) * volume (ball (0:E3) (1/64))

theorem innerMassConstant_pos : 0 < innerMassConstant := by
  unfold innerMassConstant
  have h₁ := measure_ball_pos volume (0:E2) (by norm_num : (0:ℝ)<1/32)
  have h₂ := measure_ball_pos volume (0:E3) (by norm_num : (0:ℝ)<1/64)
  positivity

theorem innerMassConstant_ne_top : innerMassConstant ≠ ⊤ := by
  unfold innerMassConstant
  finiteness

private theorem innerX_norm {m : ℝ} (hm : 0 < m) {x : E2} (hx : x ∈ innerX m) :
    m/64 ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ m/16 := by
  have ha : ‖axisPoint‖ = 3/16 := by norm_num [axisPoint,EuclideanSpace.single,PiLp.norm_single]
  have hc : ‖Real.sqrt m • axisPoint‖ = Real.sqrt m * (3/16) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),ha]
  have hd : dist x (Real.sqrt m • axisPoint) < Real.sqrt m * (1/32) := hx
  have hupper := dist_triangle x (Real.sqrt m • axisPoint) 0
  have hlower := dist_triangle (Real.sqrt m • axisPoint) x 0
  simp only [dist_zero_right] at hupper hlower
  rw [dist_comm] at hlower
  rw [hc] at hupper hlower
  have h₁ : Real.sqrt m / 8 ≤ ‖x‖ := by linarith [Real.sqrt_nonneg m]
  have h₂ : ‖x‖ ≤ Real.sqrt m / 4 := by linarith [Real.sqrt_nonneg m]
  have h₃ := (sq_le_sq₀ (by positivity) (norm_nonneg x)).mpr h₁
  have h₄ := (sq_le_sq₀ (norm_nonneg x) (by positivity)).mpr h₂
  constructor <;> nlinarith [Real.sq_sqrt hm.le]

theorem inner_block_subset {m : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1 / 64) (e : Direction) :
    productCoord ⁻¹' (innerX m ×ˢ innerY e) ⊆ splitBall hm e := by
  intro z hz
  apply mem_ball_of_cartesian_block hm hm₁ e z (innerX_norm hm hz.1).2
  exact (show dist (polarL z.val) e.val < 1/64 from hz.2).le

theorem inner_block_density {m : ℝ} (hm : 0 < m) (e : Direction) {z : E2 × E3}
    (hz : z ∈ innerX m ×ˢ innerY e) : (1/256 : ℝ)^2/8 ≤ productDensity m z := by
  have hx := (innerX_norm hm hz.1).1
  have hr : 1/256 ≤ productRadius m z.1 := by
    unfold productRadius
    have hu : 1/256 ≤ ‖z.1‖^2 / (4*m) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hd : dist z.2 e.val < 1/64 := hz.2
  have hU := dist_triangle z.2 e.val 0
  have hL := dist_triangle e.val z.2 0
  simp only [dist_zero_right] at hU hL
  have he : ‖e.val‖ = 1 := by simp
  rw [he] at hU
  rw [he,dist_comm] at hL
  have hpos : 0 < ‖z.2‖ := by linarith
  have hb : ‖z.2‖ ≤ 2 := by linarith
  have hb' := pow_le_pow_left₀ hpos.le hb 3
  have hr' := (sq_le_sq₀ (by norm_num) (by linarith)).mpr hr
  unfold productDensity
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [hb',hr']

theorem volume_splitBall_lower {m : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1 / 64) (e : Direction) :
    ENNReal.ofReal m * innerMassConstant ≤ metricVolume hm (splitBall hm e) := by
  let s := innerX m ×ˢ innerY e
  have hs : MeasurableSet s := measurableSet_ball.prod measurableSet_ball
  have hcoord := setLIntegral_productCoord hm hs (F := fun _ => 1) measurable_const
  simp only [lintegral_const,Measure.restrict_apply_univ,one_mul,mul_one] at hcoord
  have hx : volume (innerX m) = ENNReal.ofReal m * volume (ball (0:E2) (1/32)) := by
    unfold innerX
    rw [Measure.addHaar_ball_mul_of_pos volume _ (Real.sqrt_pos.mpr hm),
      finrank_euclideanSpace_fin,Real.sq_sqrt hm.le]
  have hy : volume (innerY e) = volume (ball (0:E3) (1/64)) :=
    Measure.addHaar_ball_center volume _ _
  have hb := setLIntegral_mono' (μ := (volume : Measure (E2 × E3))) hs
    (f := fun _ => ENNReal.ofReal ((1/256:ℝ)^2/8))
    (g := fun z => ENNReal.ofReal (productDensity m z))
    (fun z hz => ENNReal.ofReal_le_ofReal (inner_block_density hm e hz))
  rw [lintegral_const,Measure.restrict_apply_univ] at hb
  have hvol : volume s = volume (innerX m) * volume (innerY e) := Measure.prod_prod _ _
  rw [hvol,hx,hy] at hb
  rw [← hcoord] at hb
  apply le_trans _ (hb.trans (measure_mono (inner_block_subset hm hm₁ e)))
  unfold innerMassConstant
  apply le_of_eq
  ac_rfl

end DifferentialGeometry.Schwarzschild
