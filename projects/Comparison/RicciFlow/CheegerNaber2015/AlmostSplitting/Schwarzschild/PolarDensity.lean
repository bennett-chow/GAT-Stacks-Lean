/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.PolarCoordinateFields
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Density of the regular polar parametrization across the bolt and the poles -/

noncomputable section

open Manifold Set TopologicalSpace Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Schwarzschild.Polar

private def params (r τ z φ t : ℝ) : Coordinates := WithLp.toLp 2 ![r,τ,z,φ,t]

private theorem norm_horizontal (a b : ℝ) :
    ‖(⟨a,b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  dsimp
  ring

theorem exists_plane_angle (x : E2) : ∃ θ, ‖x‖ • circle θ = x := by
  let c : ℂ := ⟨x 0,x 1⟩
  have hc : ‖x‖ = ‖c‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,norm_horizontal,Fin.sum_univ_two]
  refine ⟨c.arg,?_⟩
  rw [circle_eq_coordinates,hc]
  ext i
  fin_cases i
  · exact Complex.norm_mul_cos_arg c
  · exact Complex.norm_mul_sin_arg c

theorem exists_spherical_angles (y : E3) (hy : 0 < ‖y‖) :
    ∃ z φ : ℝ, z ^ 2 ≤ 1 ∧ ‖y‖ • spherical z φ = y := by
  let c : ℂ := ⟨y 0,y 1⟩
  have hc : ‖y‖ ^ 2 = ‖c‖ ^ 2 + (y 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,norm_horizontal,Fin.sum_univ_three]
  have hz : (y 2 / ‖y‖) ^ 2 ≤ 1 := by
    rw [div_pow,div_le_one₀ (sq_pos_of_pos hy)]
    nlinarith [sq_nonneg ‖c‖]
  have hlat : ‖y‖ * latitudeFactor (y 2 / ‖y‖) = ‖c‖ := by
    apply (sq_eq_sq₀ (mul_nonneg hy.le (Real.sqrt_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr hz),div_pow]
    field_simp
    nlinarith
  refine ⟨y 2 / ‖y‖,c.arg,hz,?_⟩
  rw [spherical_eq_coordinates]
  ext i
  fin_cases i
  · change ‖y‖ * (latitudeFactor _ * Real.cos c.arg) = y 0
    rw [← mul_assoc,hlat]; exact Complex.norm_mul_cos_arg c
  · change ‖y‖ * (latitudeFactor _ * Real.sin c.arg) = y 1
    rw [← mul_assoc,hlat]; exact Complex.norm_mul_sin_arg c
  · change ‖y‖ * (y 2 / ‖y‖) = y 2
    field_simp

theorem exists_closed_polar_parameters {m : ℝ} (hm : 0 < m) (p : chartDomain) :
    ∃ w : Coordinates, m ≤ w 0 ∧ (w 2) ^ 2 ≤ 1 ∧ ambientMap m w = p.val := by
  let x := planeL p.val
  let y := polarL p.val
  have hy : 0 < ‖y‖ := by
    have h := p.property
    change 0 < polarSq p.val at h
    rw [polarSq_eq] at h
    exact (sq_pos_iff.mp h).lt_or_gt.resolve_left (not_lt_of_ge (norm_nonneg _))
  let r := m + ‖x‖ ^ 2 / (4*m)
  have hr : m ≤ r := le_add_of_nonneg_right (by positivity)
  have hρ : rho m r = ‖x‖ := by
    unfold rho r
    rw [show (4*m) * (m + ‖x‖ ^ 2 / (4*m) - m) = ‖x‖ ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (norm_nonneg _)
  obtain ⟨θ,hθ⟩ := exists_plane_angle x
  obtain ⟨z,φ,hz,hs⟩ := exists_spherical_angles y hy
  refine ⟨params r (2*m*θ) z φ (Real.log ‖y‖),hr,hz,?_⟩
  apply (WithLp.ofLp_injective 2)
  apply Prod.ext
  · change rho m r • circle (2*m*θ / (2*m)) = x
    rw [hρ,mul_div_cancel_left₀ _ (by positivity)]; exact hθ
  · change Real.exp (Real.log ‖y‖) • spherical z φ = y
    rw [Real.exp_log hy]; exact hs

theorem closed_parameters_mem_closure {m : ℝ} (w : Coordinates) (hr : m ≤ w 0)
    (hz : (w 2) ^ 2 ≤ 1) : w ∈ closure (regular m : Set Coordinates) := by
  let curve (a : ℝ) := w + a • axis 0 - (a * w 2) • axis 2
  have hc : Continuous curve := by unfold curve; fun_prop
  have hzero : curve 0 = w := by simp [curve]
  apply mem_closure_of_tendsto
    (f := curve) (b := 𝓝[>] (0 : ℝ)) (by rw [← hzero]; exact hc.continuousAt.continuousWithinAt)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with a ha
  have h0 := ha.1
  have h1 := ha.2
  have h2 : ((1-a) * w 2) ^ 2 < 1 := by
    rw [mul_pow]
    have h' : (1-a)^2 < 1 := by nlinarith [mul_pos h0 (show 0 < 2-a by linarith)]
    exact (mul_le_mul_of_nonneg_left hz (sq_nonneg _)).trans_lt (by simpa using h')
  constructor
  · change m < (w 0 + a * axis 0 0 - a * w 2 * axis 2 0)
    simp [axis_apply]; linarith
  · change 0 < 1 - (w 2 + a * axis 0 2 - a * w 2 * axis 2 2) ^ 2
    simp only [axis_apply,show (0 : Fin 5) ≠ 2 by decide,ite_false,ite_true,
      mul_zero,add_zero,mul_one]
    nlinarith

theorem continuous_ambientMap (m : ℝ) : Continuous (ambientMap m) := by
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ E2 E3).symm
  apply L.continuous.comp
  have hρ : Continuous (fun w : Coordinates => rho m (coordinate 0 w)) := by unfold rho; fun_prop
  have hlat : Continuous (fun w : Coordinates => latitudeFactor (coordinate 2 w)) := by
    unfold latitudeFactor; fun_prop
  exact (hρ.smul (contDiff_circle.continuous.comp ((coordinate 1).continuous.div_const _))).prodMk
    ((Real.continuous_exp.comp (coordinate 4).continuous).smul
      ((hlat.smul (contDiff_horizontal.continuous.comp (coordinate 3).continuous)).add
        ((coordinate 2).continuous.smul continuous_const)))

theorem denseRange_chartMap {m : ℝ} (hm : 0 < m) : DenseRange (chartMap m) := by
  intro p
  obtain ⟨w,hr,hz,hw⟩ := exists_closed_polar_parameters hm p
  apply closure_subtype.mpr
  rw [← hw]
  refine closure_mono (s := ambientMap m '' (regular m : Set Coordinates)) ?_ ?_
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨chartMap m ⟨y,hy⟩,mem_range_self _,rfl⟩
  · exact image_closure_subset_closure_image (continuous_ambientMap m)
      ⟨w,closed_parameters_mem_closure w hr hz,rfl⟩

end DifferentialGeometry.Schwarzschild.Polar
