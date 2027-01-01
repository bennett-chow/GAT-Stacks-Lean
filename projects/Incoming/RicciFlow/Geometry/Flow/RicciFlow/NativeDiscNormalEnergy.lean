/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CoordinateNormalCrossingCapacity
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAffineCeiling

/-! # Exact cancellation of the logarithmic normal pole -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
namespace DifferentialGeometry.PDE.RicciFlow

/-- Exact logarithmic energy off the first coordinate divisor.
The second part derives cancellation from the tangential rank. -/
def nativeDiscNormalEnergyContract : Prop :=
  ∀ (n : ℕ) (B : Semipositive.Field (n + 1)),
    (∀ x : Model (n + 2), coordinate n x ≠ 0 →
      ‖coordinate n x‖ ^ 2 * weightedEnergy (fieldWeight B) (rawLog n) x =
        4 * normalWeight B x) ∧
    ∀ R : ℝ, 0 < R → SemipositiveGeometry ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩ B →
      (∀ x ∈ Metric.ball (0 : Model (n + 2)) (2 * R), coordinate n x = 0 →
        (RankMass.complexGram (tangentBilinear (B x))).rank ≤ n) →
      ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Metric.closedBall (0 : Model (n + 2)) R, coordinate n x ≠ 0 →
        weightedEnergy (fieldWeight B) (rawLog n) x ≤ C

open private pair_form_apply from RicciFlow.Analysis.Complex.ClosedFormLogarithmicEnergy

private lemma raw_derivative {n : ℕ} (x : Model (n + 2)) (hx : coordinate n x ≠ 0)
    (v : Model (n + 2)) :
    fderiv ℝ (rawLog n) x v =
      -(‖x 0‖ ^ 2)⁻¹ * (2 * ((v 0).re * (x 0).re + (v 0).im * (x 0).im)) := by
  let a := (coordinate n).restrictScalars ℝ
  have hp : ‖a x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  have hd := (((a.hasFDerivAt (x := x)).norm_sq.log hp).neg).fderiv
  change fderiv ℝ (-(fun y => Real.log (‖a y‖ ^ 2))) x v = _
  rw [hd]
  simp only [_root_.neg_apply, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, two_smul, smul_eq_mul, Complex.inner,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, a,
    ContinuousLinearMap.coe_restrictScalars', coordinate_apply]
  ring

private def energy_pair {n : ℕ} (p : Model n →L[ℝ] ℝ) : RealForm n 2 :=
  ofSubsingletonLIE (𝕜 := ℝ) (E := Model n) (F := ℝ) (0 : Fin 1) p ∧[ℝ] dCMap n p

private lemma raw_form {n : ℕ} (x : Model (n + 2)) (hx : coordinate n x ≠ 0) :
    (‖coordinate n x‖ ^ 2) • energy_pair (fderiv ℝ (rawLog n) x) =
      (4 : ℝ) • energy_pair (normalCovector n) := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
    energy_pair, energy_pair, pair_form_apply, pair_form_apply]
  have hn : ‖x 0‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  simp only [raw_derivative x hx, complexJ_apply, normalCovector_apply, coordinate_apply,
    PiLp.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  generalize hq : ‖x 0‖ ^ 2 = q at hn ⊢
  field_simp
  rw [← hq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Differentiate the unregularized logarithm off its zero
set. Use the two-form identity before estimating the field,
so no inverse of the possibly degenerate metric occurs. -/
theorem native_disc_normal_energy : nativeDiscNormalEnergyContract := by
  intro n B
  have he (x : Model (n + 2)) (hx : coordinate n x ≠ 0) :
      ‖coordinate n x‖ ^ 2 * weightedEnergy (fieldWeight B) (rawLog n) x =
        4 * normalWeight B x := by
    have h := congrArg (weightedTrace (fieldWeight B x)) (raw_form x hx)
    rw [weightedTrace_smul, weightedTrace_smul] at h
    unfold weightedEnergy normalWeight weightedPair
    rw [mul_left_comm, mul_left_comm (4 : ℝ)]
    exact congrArg (2 * ·) h
  refine ⟨he, ?_⟩
  intro R hR hB hr
  obtain ⟨A, ha, hw⟩ := normalWeight_quadratic hR hB hr
  refine ⟨4 * A, by positivity, ?_⟩
  intro x hxr hx
  apply le_of_mul_le_mul_left _ (pow_pos (norm_pos_iff.mpr hx) 2)
  rw [he x hx]
  exact (mul_le_mul_of_nonneg_left (hw x hxr).2 (by norm_num : (0 : ℝ) ≤ 4)).trans_eq
    (by ring)

end DifferentialGeometry.PDE.RicciFlow
end
