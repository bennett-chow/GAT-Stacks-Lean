/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.ModeBounds
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.NativeObstruction
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative

/-! # Original-manifold gradient, Gram error and Hessian estimates across the bolt -/

noncomputable section

open Manifold Set
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Schwarzschild

def originalGram {m : ℝ} (hm : 0 < m) (e : Direction) (a b : Fin 3) (x : chartDomain) :=
  (metric m hm).inner x (gradFun (metric m hm) (cartComponent m e a) x)
    (gradFun (metric m hm) (cartComponent m e b) x)

def originalHessEnergy {m : ℝ} (hm : 0 < m) (e : Direction) (a : Fin 3) (x : chartDomain) :=
  normSq0S (metric m hm) x 2 (hessTensorAt (metric m hm) (cartComponent m e a) x)

theorem continuous_originalGram {m : ℝ} (hm : 0 < m) (e : Direction) (a b : Fin 3) :
    Continuous (originalGram hm e a b) :=
  (contMDiffOn_univ.mp (contMDiffOn_inner_gradFun _ isOpen_univ
    (contMDiff_cartComponent hm e a).contMDiffOn
    (contMDiff_cartComponent hm e b).contMDiffOn)).continuous

theorem continuous_originalHessEnergy {m : ℝ} (hm : 0 < m) (e : Direction) (a : Fin 3) :
    Continuous (originalHessEnergy hm e a) :=
  continuous_iff_continuousAt.mpr (fun x => continuousAt_normSq_hessTensorAt_of_contMDiffOn _
    isOpen_univ (contMDiff_cartComponent hm e a).contMDiffOn (mem_univ x))

open Polar in
private theorem frame_row_unit {m : ℝ} (w : regular m) (a : Fin 3) :
    sph a w.val ^ 2 + mer a w.val ^ 2 + az a w.val ^ 2 = 1 := by
  simpa only [pow_two,ite_true] using frame_components w a a

theorem direction_component_le (e : Direction) (a : Fin 3) : |e.val a| ≤ 1 := by
  have h := PiLp.norm_apply_le e.val a
  have he : ‖e.val‖ = 1 := by simp
  simpa [Real.norm_eq_abs,he] using h

private theorem correction_component_le {m : ℝ} (hm : 0 < m) (e : Direction) (a : Fin 3) :
    |m * e.val a| ≤ m := by
  rw [abs_mul,abs_of_pos hm]
  exact mul_le_of_le_one_right hm.le (direction_component_le e a)

open Polar in
private theorem chartMap_axial {m : ℝ} (w : regular m) : axial (chartMap m w) = w.val 4 := by
  rw [axial_eq]
  change Real.log ‖polarL (chartMap m w).val‖ = _
  rw [axial_chartMap,Real.log_exp]

open Polar in
theorem global_gram_error {m : ℝ} (hm : 0 < m) (e : Direction) (a b : Fin 3) (x : chartDomain) :
    |originalGram hm e a b x - (if a = b then 1 else 0)| ≤
      m / cartRadius m x.val + gramPerturbationBound m (cartRadius m x.val) (axial x) := by
  have hR := (contMDiff_radius m).continuous
  have hT := contMDiff_axial.continuous
  refine (denseRange_chartMap hm).induction_on x (isClosed_le
    ((continuous_originalGram hm e a b).sub continuous_const).abs
    (show Continuous (fun q : chartDomain =>
      m / cartRadius m q.val + gramPerturbationBound m (cartRadius m q.val) (axial q)) by
      unfold gramPerturbationBound
      fun_prop (disch := exact fun _ => (cartRadius_pos hm _).ne'))) ?_
  intro w
  unfold originalGram
  rw [cartComponent_gram_chartMap,polar_radius hm,chartMap_axial,← frame_components w a b]
  exact gram_error_bound hm w.property.1.le (correction_component_le hm e a)
    (correction_component_le hm e b) (frame_row_unit w a) (frame_row_unit w b) _

open Polar in
theorem global_gradient_square {m : ℝ} (hm : 0 < m) (e : Direction) (a : Fin 3) (x : chartDomain) :
    originalGram hm e a a x ≤ 1 + gramPerturbationBound m (cartRadius m x.val) (axial x) := by
  have hR := (contMDiff_radius m).continuous
  have hT := contMDiff_axial.continuous
  refine (denseRange_chartMap hm).induction_on x (isClosed_le (continuous_originalGram hm e a a)
    (show Continuous (fun q : chartDomain =>
      1 + gramPerturbationBound m (cartRadius m q.val) (axial q)) by
      unfold gramPerturbationBound; fun_prop)) ?_
  intro w
  unfold originalGram
  rw [cartComponent_gram_chartMap,polar_radius hm,chartMap_axial]
  exact grad_square_bound hm w.property.1.le (correction_component_le hm e a) (frame_row_unit w a) _

open Polar in
theorem global_hessian_energy {m : ℝ} (hm : 0 < m) (e : Direction) (a : Fin 3) (x : chartDomain) :
    originalHessEnergy hm e a x ≤ 2 * (m / cartRadius m x.val ^ 2)^2 + 40*m^2 := by
  have hR := (contMDiff_radius m).continuous
  refine (denseRange_chartMap hm).induction_on x (isClosed_le (continuous_originalHessEnergy hm e a)
    (show Continuous (fun q : chartDomain => 2 * (m / cartRadius m q.val ^ 2)^2 + 40*m^2) by
      fun_prop (disch := exact fun _ => pow_ne_zero _ (cartRadius_pos hm _).ne'))) ?_
  intro w
  unfold originalHessEnergy
  rw [cartComponent_energy_chartMap,polar_radius hm]
  exact hessian_energy_bound hm w.property.1.le (correction_component_le hm e a)
    (frame_row_unit w a)

private theorem small_ball_perturbation {m : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1 / 4) (e : Direction)
    {x : chartDomain} (hx : x ∈ riemannianBallOf (metric m hm) (boltLine e 0) (1 / 4)) :
    Polar.gramPerturbationBound m (cartRadius m x.val) (axial x) ≤ 2*m + 2*m^2 := by
  obtain ⟨hR,hT⟩ := ball_subset_cylinder hm hm₁ e hx
  rw [radius_ofCartesian] at hR
  rw [← axial_eq] at hT
  have hRs := (sq_le_sq₀ (cartRadius_pos hm _).le (by norm_num)).mpr hR
  have hTs := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hT
  rw [sq_abs] at hTs
  unfold Polar.gramPerturbationBound
  nlinarith only [mul_le_mul_of_nonneg_left hR hm.le,
    mul_le_mul_of_nonneg_left (add_le_add hRs hTs) (sq_nonneg m)]

theorem small_ball_gradient {m : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1 / 4) (e : Direction) (a : Fin 3)
    {x : chartDomain} (hx : x ∈ riemannianBallOf (metric m hm) (boltLine e 0) (1 / 4)) :
    Real.sqrt (originalGram hm e a a x) ≤ 1 + 2*m := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by nlinarith [global_gradient_square hm e a x,
    small_ball_perturbation hm hm₁ e hx,sq_nonneg m]⟩

theorem small_ball_squared_gram_error {m : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1 / 4) (e : Direction)
    (a b : Fin 3) {x : chartDomain}
    (hx : x ∈ riemannianBallOf (metric m hm) (boltLine e 0) (1 / 4)) :
    (originalGram hm e a b x - (if a = b then 1 else 0))^2 ≤ 9*m^2/(cartRadius m x.val)^2 := by
  have hR := (ball_subset_cylinder hm hm₁ e hx).1
  rw [radius_ofCartesian] at hR
  have hr := cartRadius_pos hm x.val
  have hp := small_ball_perturbation hm hm₁ e hx
  have h₁ : Polar.gramPerturbationBound m (cartRadius m x.val) (axial x) ≤ 4*m := by
    nlinarith [mul_le_mul_of_nonneg_left hm₁ hm.le]
  have h₂ : 4*m ≤ 2*(m/cartRadius m x.val) := by
    rw [← mul_div_assoc,le_div_iff₀ hr]
    nlinarith [mul_le_mul_of_nonneg_left hR hm.le]
  have h := global_gram_error hm e a b x
  let q := originalGram hm e a b x - (if a = b then 1 else 0)
  have hq : |q| ≤ 3*(m/cartRadius m x.val) := by
    calc
      |q| ≤ _ := h
      _ ≤ m/cartRadius m x.val + 2*(m/cartRadius m x.val) := add_le_add_right (h₁.trans h₂) _
      _ = _ := by ring
  have hs := (sq_le_sq₀ (abs_nonneg q) (by positivity : 0 ≤ 3*(m/cartRadius m x.val))).mpr hq
  rw [sq_abs] at hs
  exact hs.trans_eq (by ring)

end DifferentialGeometry.Schwarzschild
