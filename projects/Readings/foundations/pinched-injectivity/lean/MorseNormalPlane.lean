/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Geometry.Comparison.RoundShortening
import Mathlib.Analysis.Normed.Module.Connected

/-! # Going around a geodesic in its two negative normal directions -/

noncomputable section

namespace RicciFlow.Geometry.MorseNormalPlane

open Real MeasureTheory Set
open scoped RealInnerProductSpace

abbrev Four := EuclideanSpace ℝ (Fin 4)
abbrev Three := RoundShortening.Space

def spreadVec (φ : ℝ) (v : Three) : Four :=
  WithLp.toLp 2 ![v 0, v 1, v 2 * cos φ, v 2 * sin φ]

/-- Rotate the normal coordinate into a fixed direction in the last two axes. -/
def spread (φ : ℝ) : Three →ₗᵢ[ℝ] Four where
  toFun := spreadVec φ
  map_add' x y := by
    ext i
    fin_cases i <;> simp [spreadVec, add_mul]
  map_smul' t x := by
    ext i
    fin_cases i <;> simp [spreadVec, mul_assoc]
  norm_map' x := by
    have h : ‖spreadVec φ x‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [spreadVec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs, mul_pow]
      nlinarith [congrArg (fun u : ℝ => x 2 ^ 2 * u) (sin_sq_add_cos_sq φ)]
    change ‖spreadVec φ x‖ = ‖x‖
    nlinarith [norm_nonneg (spreadVec φ x), norm_nonneg x]

def loop (a φ θ : ℝ) : Four := spread φ (RoundShortening.path 2 a θ)

-- BEGIN READER closed_on_sphere
theorem closed_on_sphere (a φ θ : ℝ) :
    ‖loop a φ θ‖ = 1 ∧ loop a φ 0 = loop a φ π := by
  constructor
  · simpa [loop] using RoundShortening.on_sphere 2 a θ
  · simp [loop, RoundShortening.path, Real.sin_two_pi, Real.cos_two_pi]
-- END READER closed_on_sphere

-- BEGIN READER constant_speed_in_direction
theorem constant_speed_in_direction (a φ θ : ℝ) :
    ‖deriv (loop a φ) θ‖ = ‖RoundShortening.velocity 2 a θ‖ := by
  have h := (spread φ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ
    (RoundShortening.path_derivative 2 a θ)
  have he : HasDerivAt (loop a φ) (spread φ (RoundShortening.velocity 2 a θ)) θ := h
  rw [he.deriv, LinearIsometry.norm_map]
-- END READER constant_speed_in_direction

/-- Use parameter t = θ/π in [0,1], with no factor one half in the energy. -/
def basedEnergy (a φ : ℝ) : ℝ := π * ∫ θ in (0 : ℝ)..π, ‖deriv (loop a φ) θ‖ ^ 2

-- BEGIN READER based_energy
theorem based_energy (a φ : ℝ) :
    basedEnergy a φ = 4 * π * RoundShortening.energy 2 a := by
  unfold basedEnergy RoundShortening.energy
  have h (θ : ℝ) : ‖deriv (loop a φ) θ‖ =
      ‖deriv (RoundShortening.path 2 a) θ‖ := by
    rw [constant_speed_in_direction, (RoundShortening.path_derivative 2 a θ).deriv]
  simp_rw [h]
  ring
-- END READER based_energy

-- BEGIN READER detour_below_the_geodesic
theorem detour_below_the_geodesic {a : ℝ} (ha : 0 < a) (half : a ≤ 1 / 2) (φ : ℝ) :
    basedEnergy a φ ≤ (2*π)^2 * (1 - 5*a^2/32) ∧ basedEnergy a φ < (2*π)^2 := by
  have upper := (RoundShortening.finite_energy_bounds (m := 2) (by norm_num) ha.le
    (by linarith : a ≤ 1)).2
  have fourth : a^4 ≤ (1/4)*a^2 := by
    nlinarith [mul_nonneg (sq_nonneg a) (mul_nonneg (sub_nonneg.mpr half)
      (show 0 ≤ 1/2+a by linarith))]
  rw [based_energy]
  have bound : RoundShortening.energy 2 a ≤ π * (1 - 5*a^2/32) := by
    nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr fourth), mul_nonneg pi_pos.le (sq_nonneg a)]
  have whole := mul_le_mul_of_nonneg_left bound (show 0 ≤ 4*π by positivity)
  constructor
  · nlinarith
  · nlinarith [mul_pos (sq_pos_of_pos pi_pos) (sq_pos_of_pos ha)]
-- END READER detour_below_the_geodesic

-- BEGIN READER connected_normal_directions
theorem connected_normal_directions (r : ℝ) (hr : 0 ≤ r) :
    IsPathConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r) := by
  apply isPathConnected_sphere _ _ hr
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num
-- END READER connected_normal_directions

-- BEGIN READER opposite_bends
theorem opposite_bends (a θ : ℝ) :
    loop a π θ = loop (-a) 0 θ := by
  ext i
  fin_cases i <;> simp [loop, spread, spreadVec, RoundShortening.path, RoundShortening.vector]
-- END READER opposite_bends

-- BEGIN READER continuous_family
theorem continuous_family (a : ℝ) : Continuous (fun p : ℝ × ℝ => loop a p.1 p.2) := by
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
  apply T.continuous.comp
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun p : ℝ × ℝ => cos (a * sin p.2) * cos (2 * p.2))
    fun_prop
  · change Continuous (fun p : ℝ × ℝ => cos (a * sin p.2) * sin (2 * p.2))
    fun_prop
  · change Continuous (fun p : ℝ × ℝ => sin (a * sin p.2) * cos p.1)
    fun_prop
  · change Continuous (fun p : ℝ × ℝ => sin (a * sin p.2) * sin p.1)
    fun_prop
-- END READER continuous_family

-- BEGIN READER one_direction_crosses_zero
theorem one_direction_crosses_zero (r : ℝ) (hr : 0 < r) (u : ℝ → ℝ)
    (hu : ContinuousOn u (Icc 0 1)) (h₀ : u 0 = -r) (h₁ : u 1 = r) :
    ∃ t ∈ Icc (0 : ℝ) 1, u t = 0 := by
  apply intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hu
  rw [h₀,h₁]
  exact ⟨by linarith,hr.le⟩
-- END READER one_direction_crosses_zero

end RicciFlow.Geometry.MorseNormalPlane
