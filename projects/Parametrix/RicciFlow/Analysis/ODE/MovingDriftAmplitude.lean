/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.RadialTransport
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The explicit positive amplitude for an actual normal Jacobian and moving drift -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace
open DifferentialGeometry.Integral
namespace RadialTransport
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The actual nonsingular radial drift integral. -/
def driftPrimitive (W : F → F) (v : F) : ℝ := ⟪v, radialIntegral 0 W v⟫_ℝ

/-- A logarithmic form of the explicit positive normal amplitude. -/
def movingAmplitude (J : F → ℝ) (W : F → F) (v : F) : ℝ :=
  Real.exp (-(Real.log (J v) + driftPrimitive W v) / 2)

/-- Pairing with the radial vector commutes with the genuine drift integral. -/
theorem driftPrimitive_eq_integral {U : Set F} (hstar : StarConvex ℝ 0 U)
    {W : F → F} (hW : ContinuousOn W U) {v : F} (hv : v ∈ U) :
    driftPrimitive W v = ∫ u : ℝ in 0..1, ⟪v, W (u • v)⟫_ℝ := by
  have hc : ContinuousOn (fun u : ℝ => W (u • v)) (Icc (0 : ℝ) 1) :=
    hW.comp (continuous_id.smul continuous_const).continuousOn
      (fun u hu => hstar.smul_mem hv hu.1 hu.2)
  have hi : IntervalIntegrable (fun u : ℝ => W (u • v)) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le zero_le_one] using hc)
  unfold driftPrimitive radialIntegral
  simp only [pow_zero, one_smul]
  exact ((innerSL ℝ v).intervalIntegral_comp_comm hi).symm

/-- The literal original formula J inverse square root times the exponential
of minus one half of the radial drift integral. -/
theorem movingAmplitude_eq_formula {U : Set F} (hstar : StarConvex ℝ 0 U)
    {J : F → ℝ} {W : F → F} (hW : ContinuousOn W U) {v : F}
    (hv : v ∈ U) (hJ : 0 < J v) :
    movingAmplitude J W v = (Real.sqrt (J v))⁻¹ *
      Real.exp (-(1 / 2 : ℝ) * ∫ u : ℝ in 0..1, ⟪v, W (u • v)⟫_ℝ) := by
  rw [movingAmplitude, driftPrimitive_eq_integral hstar hW hv]
  rw [show -(Real.log (J v) + ∫ u : ℝ in 0..1, ⟪v, W (u • v)⟫_ℝ) / 2 =
      -(Real.log (J v) / 2) +
        (-(1 / 2 : ℝ) * ∫ u : ℝ in 0..1, ⟪v, W (u • v)⟫_ℝ) by ring]
  rw [Real.exp_add, Real.exp_neg, Real.exp_half, Real.exp_log hJ]

omit [CompleteSpace F] in
/-- Positivity is exact, independent of any asymptotic limit. -/
theorem movingAmplitude_pos (J : F → ℝ) (W : F → F) (v : F) :
    0 < movingAmplitude J W v := Real.exp_pos _

omit [CompleteSpace F] in
/-- The normalized Jacobian gives amplitude exactly one at the diagonal. -/
theorem movingAmplitude_zero (J : F → ℝ) (W : F → F) (hJ : J 0 = 1) :
    movingAmplitude J W 0 = 1 := by
  simp only [movingAmplitude, hJ, Real.log_one, driftPrimitive, inner_zero_left,
    add_zero, neg_zero, zero_div, Real.exp_zero]

/-- The nonsingular drift primitive has exactly the required Euler derivative. -/
theorem hasDerivAt_driftPrimitive_smul {U : Set F} (hU : IsOpen U)
    (hstar : StarConvex ℝ 0 U) {W : F → F} (hW : ContinuousOn W U)
    {v : F} (hv : v ∈ U) :
    HasDerivAt (fun t : ℝ => driftPrimitive W (t • v)) ⟪v, W v⟫_ℝ 1 := by
  have hd := ((hasDerivAt_id (1 : ℝ)).smul_const v).inner ℝ
    (hasDerivAt_radialIntegral_smul 0 hU hstar hW hv)
  convert hd using 1
  · rfl
  · simp only [id_eq, one_smul, Nat.cast_zero, zero_add, inner_sub_right]
    ring

/-- The explicit positive amplitude solves the radial equation determined by
the actual logarithmic Jacobian derivative and the actual drift pairing. -/
theorem hasDerivAt_movingAmplitude_smul {U : Set F} (hU : IsOpen U)
    (hstar : StarConvex ℝ 0 U) {J : F → ℝ} {W : F → F}
    (hW : ContinuousOn W U) {v : F} (hv : v ∈ U)
    (hJ : DifferentiableAt ℝ (fun w => Real.log (J w)) v) :
    HasDerivAt (fun t : ℝ => movingAmplitude J W (t • v))
      (-((1 / 2 : ℝ) * fderiv ℝ (fun w => Real.log (J w)) v v +
        (1 / 2 : ℝ) * ⟪v, W v⟫_ℝ) * movingAmplitude J W v) 1 := by
  have hj : HasDerivAt (fun t : ℝ => Real.log (J (t • v)))
      (fderiv ℝ (fun w => Real.log (J w)) v v) 1 := by
    have hbase : HasFDerivAt (fun w => Real.log (J w))
        (fderiv ℝ (fun w => Real.log (J w)) v) ((1 : ℝ) • v) := by
      simpa only [one_smul] using hJ.hasFDerivAt
    simpa only [one_smul, Function.comp_def, id_eq] using
      hbase.comp_hasDerivAt 1 ((hasDerivAt_id (1 : ℝ)).smul_const v)
  have hp := hasDerivAt_driftPrimitive_smul hU hstar hW hv
  have hd := ((hj.add hp).neg.div_const 2).exp
  convert hd using 1
  · rfl
  · simp only [movingAmplitude, Pi.neg_apply, Pi.add_apply, one_smul]
    ring

end RadialTransport
