/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.Matrix.PosDef
import RicciFlow.Geometry.Flow.RicciFlow.NativeChartPower

/-! # Singular disc Jacobian in the proper metric estimate -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The rank-one determinant can vanish on the test circle.
The fourth power is the square of the real determinant. -/
def nativeDiscJacobianContract : Prop :=
  ∀ (a : ℂ) (R : ℝ) (D : ℂ → ℝ), CircleIntegrable D 0 R →
    (∀ z ∈ sphere (0 : ℂ) |R|, ‖1 - z * a‖ ^ 4 ≤ Real.exp (D z)) →
    0 ≤ Real.circleAverage D 0 R

open Real

private theorem log_circle_floor (R : ℝ) (a : ℂ) (hr : R ≠ 0) (ha : a ≠ 0) :
    0 ≤ log ‖a‖ + circleAverage (fun z => log ‖z - a⁻¹‖) 0 R := by
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr, posLog_apply,
    zero_sub, norm_neg, norm_inv]
  have ht := le_max_right 0 (log (R⁻¹ * ‖a‖⁻¹))
  rw [log_mul (inv_ne_zero hr) (inv_ne_zero (norm_ne_zero_iff.mpr ha)),
    log_inv, log_inv] at ht ⊢
  linarith

private theorem jac_log_compare (a z : ℂ) (d : ℝ) (ha : a ≠ 0)
    (hz : z ≠ a⁻¹) (h : ‖1 - z * a‖ ^ 4 ≤ exp d) :
    (4 : ℝ) • (log ‖a‖ + log ‖z - a⁻¹‖) ≤ d := by
  have he : 1 - z * a = -(a * (z - a⁻¹)) := by
    rw [mul_sub, mul_inv_cancel₀ ha]
    ring
  rw [he, norm_neg, norm_mul] at h
  have hs := log_le_log (pow_pos (mul_pos (norm_pos_iff.mpr ha)
    (norm_pos_iff.mpr (sub_ne_zero.mpr hz))) 4) h
  rw [log_pow, log_mul (norm_ne_zero_iff.mpr ha)
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)), log_exp] at hs
  simpa using hs

/-- Change the logarithmic comparison at its one possible zero.
The circle integral is unchanged, even on the critical radius. -/
theorem native_disc_jacobian : nativeDiscJacobianContract := by
  intro a R D hd h
  by_cases hzero : R = 0 ∨ a = 0
  · apply circleAverage_nonneg_of_nonneg
    intro z hz
    apply one_le_exp_iff.mp
    have he : z * a = 0 := by
      rcases hzero with hr | ha
      · simp [hr] at hz
        simp [hz]
      · simp [ha]
    simpa [he] using h z hz
  obtain ⟨hr, ha⟩ := not_or.mp hzero
  let f := fun z : ℂ => log ‖a‖ + log ‖z - a⁻¹‖
  let g := fun z : ℂ => if z = a⁻¹ then D z else (4 : ℝ) • f z
  have hf : CircleIntegrable f 0 R :=
    (circleIntegrable_const _ _ _).fun_add (circleIntegrable_log_norm_sub_const R)
  have he : (fun z => (4 : ℝ) • f z) =ᶠ[codiscreteWithin (sphere 0 |R|)] g := by
    filter_upwards [compl_singleton_mem_codiscreteWithin a⁻¹] with z hz
    exact (ite_eq_right (show z ≠ a⁻¹ from hz)).symm
  have hg := (circleIntegrable_congr_codiscreteWithin he).mp hf.const_smul
  refine le_trans ?_ (circleAverage_mono hg hd ?_)
  · rw [← circleAverage_congr_codiscreteWithin he hr, circleAverage_fun_smul, smul_eq_mul]
    unfold f
    rw [circleAverage_fun_add (circleIntegrable_const _ _ _)
      (circleIntegrable_log_norm_sub_const R), circleAverage_const]
    exact mul_nonneg (by norm_num) (log_circle_floor R a hr ha)
  · intro z hz
    unfold g
    split
    · exact le_rfl
    · exact jac_log_compare a z (D z) ha (by assumption) (h z hz)

end DifferentialGeometry.PDE.RicciFlow
end
