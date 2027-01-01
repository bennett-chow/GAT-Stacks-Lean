/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Basic.Real.Sign

/-! Normalization and sign of the four-dimensional radial residue integral for
an arbitrary invertible linearization. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace DifferentialGeometry.FourManifold.Chern
local notation "T" => EuclideanSpace ℝ (Fin 4)

/-- The unit three-sphere has area 2π² in the radial integration formula.
The profile can be any function on the positive half-line. -/
theorem integral_normalized_radial_profile (ρ : ℝ → ℝ) :
    (∫ x : T, ρ ‖x‖ / (2*Real.pi^2*‖x‖^3)) = ∫ r in Ioi (0 : ℝ), ρ r := by
  have hdim : Module.finrank ℝ T = 4 := by simp
  have hvol : (volume : Measure T).real (Metric.ball 0 1) = Real.pi^2/2 := by
    rw [measureReal_def,InnerProductSpace.volume_ball_of_dim_even (k := 2) hdim]
    norm_num [show 0 ≤ Real.pi ^ 2 / 2 by positivity]
  rw [integral_fun_norm_addHaar volume (fun r => ρ r/(2*Real.pi^2*r^3)),hdim,hvol]
  have hi : (∫ r in Ioi (0 : ℝ), r^(4-1 : ℕ) • (ρ r/(2*Real.pi^2*r^3))) =
      (2*Real.pi^2)⁻¹ * ∫ r in Ioi (0 : ℝ), ρ r := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r (hr : 0 < r)
    simp only [smul_eq_mul]
    norm_num
    field_simp
  rw [hi]
  simp only [nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat]
  field_simp
  ring

/-- Pulling the canonical annular mass back by a nonsingular linearization,
with its oriented Jacobian, yields precisely its orientation sign. -/
theorem integral_linear_radial_residue (A : T ≃L[ℝ] T) (ρ : ℝ → ℝ) :
    let d := LinearMap.det A.toLinearMap
    (∫ x : T, d * (ρ ‖A x‖ / (2*Real.pi^2*‖A x‖^3))) =
      Real.sign d * ∫ r in Ioi (0 : ℝ), ρ r := by
  let d := LinearMap.det A.toLinearMap
  let f (z : T) := ρ ‖z‖ / (2*Real.pi^2*‖z‖^3)
  have hd : d ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
  change (∫ x : T, d * f (A x)) = _
  have hmap : (∫ x, f (A x)) = ∫ x, f x ∂Measure.map (A : T → T) volume :=
    (A.toHomeomorph.measurableEmbedding.integral_map f).symm
  rw [integral_const_mul,hmap]
  have hm : Measure.map (A : T → T) volume = ENNReal.ofReal |d⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd
  rw [hm,integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul]
  change d * (|d⁻¹| * (∫ x : T, ρ ‖x‖ / (2*Real.pi^2*‖x‖^3))) = _
  rw [integral_normalized_radial_profile, ← mul_assoc,abs_inv]
  suffices d * |d|⁻¹ = Real.sign d by rw [this]
  rcases hd.lt_or_gt with hn | hp
  · rw [abs_of_neg hn,Real.sign_of_neg hn,inv_neg,mul_neg,mul_inv_cancel₀ hd]
  · rw [abs_of_pos hp,Real.sign_of_pos hp,mul_inv_cancel₀ hd]

end DifferentialGeometry.FourManifold.Chern
